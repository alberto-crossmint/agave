//! Proof of concept: a natively-signed P-256 (secp256r1) Solana transaction
//! verified with the rules proposed by the native-secp256r1-signers SIMD draft.
//!
//! This test is the executable specification for the native-signer work:
//!
//! - A signer is identified by a per-signer **algorithm tag** (`0` = ed25519,
//!   `1` = secp256r1). Today's transactions implicitly use tag `0` everywhere.
//! - A P-256 signer's address is `SHA256(P256_ADDRESS_DOMAIN || compressed_key)`,
//!   because a 33-byte compressed P-256 key has no 32-byte form. The key is
//!   carried alongside the signature and the verifier MUST check the
//!   address/key binding before verifying the signature.
//! - P-256 signatures MUST be canonical: `1 <= r <= n-1` and `1 <= s <= n/2`
//!   (low-S), matching the secp256r1 precompile's rules in
//!   `precompiles/src/secp256r1.rs`.
//!
//! `verify_transaction` below is modeled line-for-line on the validator's real
//! verification loop (`perf/src/sigverify.rs`, `verify_packet`):
//! signatures zipped positionally against the leading static account keys —
//! extended with the per-signer algorithm dispatch the SIMD introduces.

use {
    openssl::{
        bn::{BigNum, BigNumContext},
        ec::{EcGroup, EcKey, EcPoint, PointConversionForm},
        ecdsa::EcdsaSig,
        hash::MessageDigest,
        nid::Nid,
        pkey::{PKey, Private},
        sign::Verifier,
    },
    solana_hash::Hash,
    solana_instruction::{AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_pubkey::Pubkey,
    solana_secp256r1_program::{
        COMPRESSED_PUBKEY_SERIALIZED_SIZE, FIELD_SIZE, SECP256R1_HALF_ORDER, SECP256R1_ORDER,
        SECP256R1_ORDER_MINUS_ONE, SIGNATURE_SERIALIZED_SIZE, sign_message,
    },
    solana_signature::Signature,
    solana_signer::Signer,
};

/// Domain tag fixing the address-derivation preimage space, disjoint from the
/// PDA marker (`"ProgramDerivedAddress"`) and from bare-key hashing schemes.
const P256_ADDRESS_DOMAIN: &[u8] = b"solana/secp256r1-signer:v1";

/// address = SHA256(P256_ADDRESS_DOMAIN || compressed_public_key_33)
fn derive_p256_address(carried_key: &[u8; COMPRESSED_PUBKEY_SERIALIZED_SIZE]) -> Pubkey {
    Pubkey::new_from_array(
        solana_sha256_hasher::hashv(&[P256_ADDRESS_DOMAIN, carried_key]).to_bytes(),
    )
}

/// A transaction-level signature with the SIMD's per-signer algorithm tag.
enum NativeSignature {
    /// Tag 0: the address is the ed25519 public key; no carried key.
    Ed25519(Signature),
    /// Tag 1: the address is `SHA256(domain || carried_key)`; the 33-byte
    /// compressed key travels with the signature.
    Secp256r1 {
        signature: [u8; SIGNATURE_SERIALIZED_SIZE],
        carried_key: [u8; COMPRESSED_PUBKEY_SERIALIZED_SIZE],
    },
}

#[derive(Debug, PartialEq, Eq)]
enum VerifyError {
    /// `SHA256(domain || carried_key)` does not equal the claimed account key.
    AddressKeyMismatch,
    /// `r` or `s` out of range, including high-S (`s > n/2`) malleated forms.
    SignatureOutOfRange,
    /// The carried key is not a valid P-256 point.
    InvalidPublicKey,
    /// The signature does not verify over the message.
    InvalidSignature,
}

/// The validator loop of `perf/src/sigverify.rs` (signatures zipped
/// positionally against the leading static account keys), extended with the
/// SIMD's per-signer algorithm dispatch.
fn verify_transaction(
    signatures: &[NativeSignature],
    static_account_keys: &[Pubkey],
    message: &[u8],
) -> Result<(), VerifyError> {
    assert!(
        signatures.len() <= static_account_keys.len(),
        "each signature must be paired with a static account key"
    );
    signatures
        .iter()
        .zip(static_account_keys.iter())
        .try_for_each(|(signature, pubkey)| match signature {
            NativeSignature::Ed25519(signature) => signature
                .verify(pubkey.as_ref(), message)
                .then_some(())
                .ok_or(VerifyError::InvalidSignature),
            NativeSignature::Secp256r1 {
                signature,
                carried_key,
            } => verify_p256_signer(signature, carried_key, pubkey, message),
        })
}

/// Native P-256 verification: address/key binding, canonical range / low-S
/// checks, then ECDSA over SHA256(message) — the range and ECDSA steps are
/// modeled on `precompiles/src/secp256r1.rs`.
fn verify_p256_signer(
    signature: &[u8; SIGNATURE_SERIALIZED_SIZE],
    carried_key: &[u8; COMPRESSED_PUBKEY_SERIALIZED_SIZE],
    claimed_address: &Pubkey,
    message: &[u8],
) -> Result<(), VerifyError> {
    // (b) address/key binding: the carried key must hash to the claimed
    // account key, otherwise any valid key/signature pair could authorize
    // any victim address.
    if derive_p256_address(carried_key) != *claimed_address {
        return Err(VerifyError::AddressKeyMismatch);
    }

    let half_order =
        BigNum::from_slice(&SECP256R1_HALF_ORDER).map_err(|_| VerifyError::InvalidSignature)?;
    let order_minus_one = BigNum::from_slice(&SECP256R1_ORDER_MINUS_ONE)
        .map_err(|_| VerifyError::InvalidSignature)?;
    let one = BigNum::from_u32(1).map_err(|_| VerifyError::InvalidSignature)?;

    let r =
        BigNum::from_slice(&signature[..FIELD_SIZE]).map_err(|_| VerifyError::InvalidSignature)?;
    let s =
        BigNum::from_slice(&signature[FIELD_SIZE..]).map_err(|_| VerifyError::InvalidSignature)?;

    // (d) canonical range checks incl. mandatory low-S (`s <= n/2`).
    let within_range = r >= one && r <= order_minus_one && s >= one && s <= half_order;
    if !within_range {
        return Err(VerifyError::SignatureOutOfRange);
    }

    // (c) the carried key must decode to a valid point on P-256.
    let group = EcGroup::from_curve_name(Nid::X9_62_PRIME256V1)
        .map_err(|_| VerifyError::InvalidSignature)?;
    let mut ctx = BigNumContext::new().map_err(|_| VerifyError::InvalidSignature)?;
    let point = EcPoint::from_bytes(&group, carried_key, &mut ctx)
        .map_err(|_| VerifyError::InvalidPublicKey)?;
    let key = EcKey::from_public_key(&group, &point).map_err(|_| VerifyError::InvalidPublicKey)?;
    let pkey = PKey::from_ec_key(key).map_err(|_| VerifyError::InvalidPublicKey)?;

    // (e) ECDSA over SHA256(message) against the carried key.
    let der = EcdsaSig::from_private_components(r, s)
        .and_then(|sig| sig.to_der())
        .map_err(|_| VerifyError::InvalidSignature)?;
    let mut verifier =
        Verifier::new(MessageDigest::sha256(), &pkey).map_err(|_| VerifyError::InvalidSignature)?;
    verifier
        .update(message)
        .map_err(|_| VerifyError::InvalidSignature)?;
    verifier
        .verify(&der)
        .ok()
        .filter(|verified| *verified)
        .map(|_| ())
        .ok_or(VerifyError::InvalidSignature)
}

/// Test-side P-256 keypair producing low-S signatures via the SDK's
/// `sign_message` (the same routine the precompile path uses).
struct P256Keypair {
    key: EcKey<Private>,
}

impl P256Keypair {
    fn new() -> Self {
        let group = EcGroup::from_curve_name(Nid::X9_62_PRIME256V1).unwrap();
        Self {
            key: EcKey::generate(&group).unwrap(),
        }
    }

    fn compressed_pubkey(&self) -> [u8; COMPRESSED_PUBKEY_SERIALIZED_SIZE] {
        let group = EcGroup::from_curve_name(Nid::X9_62_PRIME256V1).unwrap();
        let mut ctx = BigNumContext::new().unwrap();
        self.key
            .public_key()
            .to_bytes(&group, PointConversionForm::COMPRESSED, &mut ctx)
            .unwrap()
            .try_into()
            .unwrap()
    }

    fn derived_address(&self) -> Pubkey {
        derive_p256_address(&self.compressed_pubkey())
    }

    fn sign(&self, message: &[u8]) -> [u8; SIGNATURE_SERIALIZED_SIZE] {
        sign_message(message, &self.key.private_key_to_der().unwrap()).unwrap()
    }

    fn native_signature(&self, message: &[u8]) -> NativeSignature {
        NativeSignature::Secp256r1 {
            signature: self.sign(message),
            carried_key: self.compressed_pubkey(),
        }
    }
}

fn blockhash() -> Hash {
    Hash::new_from_array([7u8; 32])
}

/// A transfer message whose fee payer (account 0) is the P-256 derived address.
fn p256_paid_transfer_message(payer: &Pubkey) -> Message {
    let recipient = Pubkey::new_from_array([0xAA; 32]);
    let transfer = solana_system_interface::instruction::transfer(payer, &recipient, 1_000);
    Message::new_with_blockhash(&[transfer], Some(payer), &blockhash())
}

#[test]
fn p256_only_signer_verifies() {
    let signer = P256Keypair::new();
    let address = signer.derived_address();

    let message = p256_paid_transfer_message(&address);
    assert_eq!(message.header.num_required_signatures, 1);
    assert_eq!(message.account_keys[0], address);
    let message_bytes = message.serialize();

    let signature = signer.native_signature(&message_bytes);

    println!("=== Native P-256 transaction (P-256 is the sole signer & fee payer) ===");
    println!(
        "P-256 compressed pubkey (33B): {}",
        hex::encode(signer.compressed_pubkey())
    );
    println!("Derived Solana address (32B) : {address}");
    println!(
        "Signed message length        : {} bytes",
        message_bytes.len()
    );
    if let NativeSignature::Secp256r1 { signature, .. } = &signature {
        println!("P-256 signature (64B, low-S) : {}", hex::encode(signature));
    }
    let result = verify_transaction(&[signature], &message.account_keys, &message_bytes);
    println!("Network verification result  : {result:?}");

    assert_eq!(result, Ok(()));
}

#[test]
fn mixed_ed25519_and_p256_signers_verify() {
    let ed_signer = Keypair::new();
    let p256_signer = P256Keypair::new();

    // Both keys are required signers of the same instruction; the ed25519 key
    // is the fee payer (account 0), the P-256 derived address is signer 1.
    let instruction = Instruction::new_with_bytes(
        Pubkey::new_from_array([0xBB; 32]),
        &[42],
        vec![
            AccountMeta::new(ed_signer.pubkey(), true),
            AccountMeta::new(p256_signer.derived_address(), true),
        ],
    );
    let message =
        Message::new_with_blockhash(&[instruction], Some(&ed_signer.pubkey()), &blockhash());
    assert_eq!(message.header.num_required_signatures, 2);
    let message_bytes = message.serialize();

    let signatures = vec![
        NativeSignature::Ed25519(ed_signer.sign_message(&message_bytes)),
        p256_signer.native_signature(&message_bytes),
    ];

    assert_eq!(
        verify_transaction(&signatures, &message.account_keys, &message_bytes),
        Ok(())
    );
}

#[test]
fn tampered_message_fails() {
    let signer = P256Keypair::new();
    let mut message = p256_paid_transfer_message(&signer.derived_address());
    let signature = signer.native_signature(&message.serialize());

    // Change the blockhash after signing: the signature must no longer bind.
    message.recent_blockhash = Hash::new_from_array([9u8; 32]);
    let tampered_bytes = message.serialize();

    assert_eq!(
        verify_transaction(&[signature], &message.account_keys, &tampered_bytes),
        Err(VerifyError::InvalidSignature)
    );
}

#[test]
fn high_s_malleated_signature_rejected() {
    let signer = P256Keypair::new();
    let message = p256_paid_transfer_message(&signer.derived_address());
    let message_bytes = message.serialize();

    let signature = signer.sign(&message_bytes);

    // `sign_message` normalizes to low-S.
    let s = BigNum::from_slice(&signature[FIELD_SIZE..]).unwrap();
    let half_order = BigNum::from_slice(&SECP256R1_HALF_ORDER).unwrap();
    assert!(s <= half_order, "sign_message must emit low-S signatures");

    // Malleate: (r, s) -> (r, n - s). This sibling is a *valid* ECDSA
    // signature for the same message and key...
    let order = BigNum::from_slice(&SECP256R1_ORDER).unwrap();
    let mut high_s = BigNum::new().unwrap();
    high_s.checked_sub(&order, &s).unwrap();
    let mut malleated = signature;
    malleated[FIELD_SIZE..].copy_from_slice(&high_s.to_vec_padded(FIELD_SIZE as i32).unwrap());

    let group = EcGroup::from_curve_name(Nid::X9_62_PRIME256V1).unwrap();
    let mut ctx = BigNumContext::new().unwrap();
    let point = EcPoint::from_bytes(&group, &signer.compressed_pubkey(), &mut ctx).unwrap();
    let pkey = PKey::from_ec_key(EcKey::from_public_key(&group, &point).unwrap()).unwrap();
    let der = EcdsaSig::from_private_components(
        BigNum::from_slice(&malleated[..FIELD_SIZE]).unwrap(),
        BigNum::from_slice(&malleated[FIELD_SIZE..]).unwrap(),
    )
    .and_then(|sig| sig.to_der())
    .unwrap();
    let mut verifier = Verifier::new(MessageDigest::sha256(), &pkey).unwrap();
    verifier.update(&message_bytes).unwrap();
    assert!(
        verifier.verify(&der).unwrap(),
        "the high-S sibling is accepted by plain ECDSA — this is why low-S must be consensus"
    );

    // ...but the native verifier must reject it as non-canonical.
    let native = NativeSignature::Secp256r1 {
        signature: malleated,
        carried_key: signer.compressed_pubkey(),
    };
    assert_eq!(
        verify_transaction(&[native], &message.account_keys, &message_bytes),
        Err(VerifyError::SignatureOutOfRange)
    );
}

#[test]
fn address_key_binding_enforced() {
    let signer = P256Keypair::new();
    let other = P256Keypair::new();

    // The transaction claims `other`'s derived address, but carries `signer`'s
    // key with a signature that is perfectly valid for `signer`.
    let message = p256_paid_transfer_message(&other.derived_address());
    let message_bytes = message.serialize();
    let native = signer.native_signature(&message_bytes);

    assert_eq!(
        verify_transaction(&[native], &message.account_keys, &message_bytes),
        Err(VerifyError::AddressKeyMismatch)
    );
}

#[test]
fn wrong_signer_fails() {
    let victim = P256Keypair::new();
    let attacker = P256Keypair::new();

    let message = p256_paid_transfer_message(&victim.derived_address());
    let message_bytes = message.serialize();

    // Carrying the victim's key satisfies the address binding, but the
    // attacker cannot produce a signature that verifies against it.
    let forged = NativeSignature::Secp256r1 {
        signature: attacker.sign(&message_bytes),
        carried_key: victim.compressed_pubkey(),
    };
    assert_eq!(
        verify_transaction(&[forged], &message.account_keys, &message_bytes),
        Err(VerifyError::InvalidSignature)
    );
}

#[test]
fn derived_address_is_deterministic_and_domain_separated() {
    let signer = P256Keypair::new();
    let key = signer.compressed_pubkey();

    // Deterministic.
    assert_eq!(derive_p256_address(&key), derive_p256_address(&key));

    // Distinct keys yield distinct addresses.
    assert_ne!(
        derive_p256_address(&key),
        derive_p256_address(&P256Keypair::new().compressed_pubkey())
    );

    // Domain separation: the address differs from a bare-key hash and from a
    // PDA-marker-domain hash of the same key, so the schemes cannot collide.
    let bare_hash = solana_sha256_hasher::hashv(&[&key]).to_bytes();
    let pda_domain_hash = solana_sha256_hasher::hashv(&[b"ProgramDerivedAddress", &key]).to_bytes();
    assert_ne!(derive_p256_address(&key).to_bytes(), bare_hash);
    assert_ne!(derive_p256_address(&key).to_bytes(), pda_domain_hash);
}
