# Cryptographic Timestamp Proof — paper_optical-cavity-chemistry-paradox (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_optical-cavity-chemistry-paradox (v1)`
- **Proof Package Generated:** `2026-12-20 10:19:07 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `4b756f6503fb4d19662426f2edc7b7c2e26cc45ea8ab412acd6bf381379f6d25`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 10:19:00 UTC** (signed by DigiCert, serial `0x54D0EF3E8B513CB058BFAF650833A77F`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 10:19 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `SHA256SUMS` | 5,314 | `ec93f6b8fa0157551b41c89ee6c36b77c099fc457db413a6ee03f455a0f41227` |
| `optical_cavity_chemistry_paradox_v1.pdf` | 993,349 | `b7526f4b84a095c9aa7cd5a804c3689158a7dc05efe8810ae7bc11fc65cf808f` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `4b756f6503fb4d19662426f2edc7b7c2e26cc45ea8ab412acd6bf381379f6d25`) at **`2026-12-20 10:19:00 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `optical_cavity_chemistry_paradox_v1.pdf.tsr` certifies `optical_cavity_chemistry_paradox_v1.pdf` (SHA-256 `b7526f4b84a095c9aa7cd5a804c3689158a7dc05efe8810ae7bc11fc65cf808f`) at **`2026-12-20 10:19:00 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `4b756f6503fb4d19662426f2edc7b7c2e26cc45ea8ab412acd6bf381379f6d25`) — **Pending Bitcoin confirmation — submitted 2026-12-20 10:19 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `optical_cavity_chemistry_paradox_v1.pdf.ots` certifies `optical_cavity_chemistry_paradox_v1.pdf` (SHA-256 `b7526f4b84a095c9aa7cd5a804c3689158a7dc05efe8810ae7bc11fc65cf808f`) — **Pending Bitcoin confirmation — submitted 2026-12-20 10:19 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **GitHub:** https://github.com/david44hello/paper_optical-cavity-chemistry-paradox
- **Wayback Machine** (`https://github.com/david44hello/paper_optical-cavity-chemistry-paradox`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_optical-cavity-chemistry-paradox`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_optical-cavity-chemistry-paradox (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `optical_cavity_chemistry_paradox_v1.pdf` and `optical_cavity_chemistry_paradox_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
