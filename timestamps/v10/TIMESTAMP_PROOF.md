# Cryptographic Timestamp Proof — paper_grh-elliptic-curves-totally-real-cm (v10)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_grh-elliptic-curves-totally-real-cm (v10)`
- **Proof Package Generated:** `2026-12-23 21:40:15 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `0d23db2487c69cf8fd8aa32c446b463d0191d3c65382a1a156a04110e840f89e`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 21:40:13 UTC** (signed by DigiCert, serial `0x964F9B34E4E24BF989D4698AFA16A032`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 21:40 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `grh_elliptic_curves_totally_real_cm_v10_frozen.pdf` | 700,171 | `6d7211023d9c240c50ae6d0acb62aed4bf3551232790ee2d65efaa1d34b341ca` |
| `grh_elliptic_curves_totally_real_cm_v10.tex` | 84,197 | `05bd52af9f90607b6e16a450f7ae20f73711bd763c3bf27630b9642fe3d72f2d` |
| `grh_elliptic_curves_totally_real_cm_v10_source.zip` | 98,408 | `5f89b8ff08b354103d8359451bf12bcab67c1fb4d71ed0cdd3e299af1d1d7334` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `0d23db2487c69cf8fd8aa32c446b463d0191d3c65382a1a156a04110e840f89e`) at **`2026-12-23 21:40:13 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `grh_elliptic_curves_totally_real_cm_v10_frozen.pdf.tsr` certifies `grh_elliptic_curves_totally_real_cm_v10_frozen.pdf` (SHA-256 `6d7211023d9c240c50ae6d0acb62aed4bf3551232790ee2d65efaa1d34b341ca`) at **`2026-12-23 21:40:13 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `0d23db2487c69cf8fd8aa32c446b463d0191d3c65382a1a156a04110e840f89e`) — **Pending Bitcoin confirmation — submitted 2026-12-23 21:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `grh_elliptic_curves_totally_real_cm_v10_frozen.pdf.ots` certifies `grh_elliptic_curves_totally_real_cm_v10_frozen.pdf` (SHA-256 `6d7211023d9c240c50ae6d0acb62aed4bf3551232790ee2d65efaa1d34b341ca`) — **Pending Bitcoin confirmation — submitted 2026-12-23 21:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25581731
- **GitHub:** https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/v10
- **Wayback Machine** (`https://zenodo.org/records/25581731`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/v10`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_grh-elliptic-curves-totally-real-cm (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `grh_elliptic_curves_totally_real_cm_v10_frozen.pdf` and `grh_elliptic_curves_totally_real_cm_v10_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
