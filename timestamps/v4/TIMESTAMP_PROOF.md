# Cryptographic Timestamp Proof — paper_optical-cavity-chemistry-paradox (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_optical-cavity-chemistry-paradox (v4)`
- **Proof Package Generated:** `2026-12-24 00:20:29 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `6bd0e4538ba7b6eb630bdecab9bce1b230e1809f253366528ac8bde0b2a7a0c5`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 00:20:23 UTC** (signed by DigiCert, serial `0xA3A7D1F236C5E233049EB63EDBCF6153`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 00:20 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `optical_cavity_chemistry_paradox_v4.pdf` | 1,187,812 | `0b223baa9a419cb38adc5aaf63171f6c67c49f5ad8e59305bea6509f59af6540` |
| `optical_cavity_chemistry_paradox_v4.tex` | 182,726 | `949d7ee0623e5d6ccae7f6e08bb807d851469d629c64f58f65e4462d1c2bb831` |
| `optical_cavity_chemistry_paradox_v4_source.zip` | 3,195,108 | `4ff5709eedbef00e376f49206661da3f32e2775e85aad9d5c7cb7031e23b0683` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `6bd0e4538ba7b6eb630bdecab9bce1b230e1809f253366528ac8bde0b2a7a0c5`) at **`2026-12-24 00:20:23 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `optical_cavity_chemistry_paradox_v4.pdf.tsr` certifies `optical_cavity_chemistry_paradox_v4.pdf` (SHA-256 `0b223baa9a419cb38adc5aaf63171f6c67c49f5ad8e59305bea6509f59af6540`) at **`2026-12-24 00:20:23 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `6bd0e4538ba7b6eb630bdecab9bce1b230e1809f253366528ac8bde0b2a7a0c5`) — **Pending Bitcoin confirmation — submitted 2026-12-24 00:20 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `optical_cavity_chemistry_paradox_v4.pdf.ots` certifies `optical_cavity_chemistry_paradox_v4.pdf` (SHA-256 `0b223baa9a419cb38adc5aaf63171f6c67c49f5ad8e59305bea6509f59af6540`) — **Pending Bitcoin confirmation — submitted 2026-12-24 00:20 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25584333
- **GitHub:** https://github.com/david44hello/paper_optical-cavity-chemistry-paradox/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25584333`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_optical-cavity-chemistry-paradox/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_optical-cavity-chemistry-paradox`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_optical-cavity-chemistry-paradox (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `optical_cavity_chemistry_paradox_v4.pdf` and `optical_cavity_chemistry_paradox_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
