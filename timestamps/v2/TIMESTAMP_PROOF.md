# Cryptographic Timestamp Proof — paper_mixed-signature-sato-tate (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_mixed-signature-sato-tate (v2)`
- **Proof Package Generated:** `2026-12-23 02:02:36 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `4326d4e0b71932cef8434eb12e5fe77906d5b6b0c50d968a07b0f6f450f2679a`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:02:30 UTC** (signed by DigiCert, serial `0x850B3760C1C29B1BB1C836DCA23EE406`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #981263 at 2026-12-23 02:36:44 UTC** (block hash `000000000000000000020f68411ecfa154186562c617ce69ddf668625cb2da2a`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `mixed_signature_sato_tate_v2.pdf` | 1,103,588 | `b8033087d0ab67e92d718b272653fe2d0ff59505f92f47e3df610f11575a51ed` |
| `mixed_signature_sato_tate_v2_source.zip` | 252,290 | `8bf0b07c77dfceff9863848666ba8c8d959780bb771ce5642b150a789dc28eef` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `4326d4e0b71932cef8434eb12e5fe77906d5b6b0c50d968a07b0f6f450f2679a`) at **`2026-12-23 02:02:30 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `mixed_signature_sato_tate_v2.pdf.tsr` certifies `mixed_signature_sato_tate_v2.pdf` (SHA-256 `b8033087d0ab67e92d718b272653fe2d0ff59505f92f47e3df610f11575a51ed`) at **`2026-12-23 02:02:30 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `4326d4e0b71932cef8434eb12e5fe77906d5b6b0c50d968a07b0f6f450f2679a`) — **Confirmed in Bitcoin block #981263 at `2026-12-23 02:36:44 UTC`** (block `000000000000000000020f68411ecfa154186562c617ce69ddf668625cb2da2a`).
- **OpenTimestamps (`.ots`):** `mixed_signature_sato_tate_v2.pdf.ots` certifies `mixed_signature_sato_tate_v2.pdf` (SHA-256 `b8033087d0ab67e92d718b272653fe2d0ff59505f92f47e3df610f11575a51ed`) — **Confirmed in Bitcoin block #981263 at `2026-12-23 02:36:44 UTC`** (block `000000000000000000020f68411ecfa154186562c617ce69ddf668625cb2da2a`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25548876
- **GitHub:** https://github.com/david44hello/paper_mixed-signature-sato-tate/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25548876`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_mixed-signature-sato-tate/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_mixed-signature-sato-tate`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `mixed_signature_sato_tate_v2.pdf` and `mixed_signature_sato_tate_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
