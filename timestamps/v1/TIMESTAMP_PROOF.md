# Cryptographic Timestamp Proof — paper_optical-cavity-chemistry-paradox (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_optical-cavity-chemistry-paradox (v1)`
- **Proof Package Generated:** `2026-12-20 10:28:31 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `45a903daaf620ec955f13cc8683e6383a8b0fd65c9a8a90dea0614d3fe27594e`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 10:28:25 UTC** (signed by DigiCert, serial `0xCE5AC1F27B6B5C99C09BCA1157E56ED1`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 10:28 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `paper_S051_v1_edfb119b.pdf` | 993,349 | `b7526f4b84a095c9aa7cd5a804c3689158a7dc05efe8810ae7bc11fc65cf808f` |
| `paper_S051_v1_edfb119b_source.zip` | 261,747 | `cb125ae484345825be1daa8a4c75b0792d2c729c1ebf41db9bf55c9f4f524239` |
| `S051_v1_replay_archive.tar.gz` | 342,853 | `25d70841c776b5937f59a8e55819e48d8f603cbde869dc8b73eaaa8bb94b1b87` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `45a903daaf620ec955f13cc8683e6383a8b0fd65c9a8a90dea0614d3fe27594e`) at **`2026-12-20 10:28:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `paper_S051_v1_edfb119b.pdf.tsr` certifies `paper_S051_v1_edfb119b.pdf` (SHA-256 `b7526f4b84a095c9aa7cd5a804c3689158a7dc05efe8810ae7bc11fc65cf808f`) at **`2026-12-20 10:28:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `45a903daaf620ec955f13cc8683e6383a8b0fd65c9a8a90dea0614d3fe27594e`) — **Pending Bitcoin confirmation — submitted 2026-12-20 10:28 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `paper_S051_v1_edfb119b.pdf.ots` certifies `paper_S051_v1_edfb119b.pdf` (SHA-256 `b7526f4b84a095c9aa7cd5a804c3689158a7dc05efe8810ae7bc11fc65cf808f`) — **Pending Bitcoin confirmation — submitted 2026-12-20 10:28 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25446899
- **GitHub:** https://github.com/david44hello/paper_optical-cavity-chemistry-paradox/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25446899`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_optical-cavity-chemistry-paradox/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_optical-cavity-chemistry-paradox`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_optical-cavity-chemistry-paradox (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `paper_S051_v1_edfb119b.pdf` and `paper_S051_v1_edfb119b.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
