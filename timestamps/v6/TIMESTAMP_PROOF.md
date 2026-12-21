# Cryptographic Timestamp Proof — Paper 200 v6

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `Paper 200 v6`
- **Proof Package Generated:** `2026-12-21 12:44:35 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `5a1b4620d1bfba7c595086ce16dbd2102ce9e1ce58062386503a53656ea01c80`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-21 12:44:29 UTC** (signed by DigiCert, serial `0xABFB475A90F09058FE1EB644C385799E`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-21 12:44 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `grh_elliptic_curves_totally_real_cm_v6.pdf` | 682,964 | `256c4616609c77f331e02163b7703e57c7e9ed3ea587a647297cb40fe16f51ac` |
| `grh_elliptic_curves_totally_real_cm_v6_source.zip` | 98,253 | `ba025a3a629c2ad495a6223e061bf83611eaaea4f5b96a92a0800a496ef6c873` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `5a1b4620d1bfba7c595086ce16dbd2102ce9e1ce58062386503a53656ea01c80`) at **`2026-12-21 12:44:29 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `grh_elliptic_curves_totally_real_cm_v6.pdf.tsr` certifies `grh_elliptic_curves_totally_real_cm_v6.pdf` (SHA-256 `256c4616609c77f331e02163b7703e57c7e9ed3ea587a647297cb40fe16f51ac`) at **`2026-12-21 12:44:29 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `5a1b4620d1bfba7c595086ce16dbd2102ce9e1ce58062386503a53656ea01c80`) — **Pending Bitcoin confirmation — submitted 2026-12-21 12:44 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `grh_elliptic_curves_totally_real_cm_v6.pdf.ots` certifies `grh_elliptic_curves_totally_real_cm_v6.pdf` (SHA-256 `256c4616609c77f331e02163b7703e57c7e9ed3ea587a647297cb40fe16f51ac`) — **Pending Bitcoin confirmation — submitted 2026-12-21 12:44 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25486802
- **GitHub:** https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/v6
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25486802`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/v6`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_grh-elliptic-curves-totally-real-cm (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `grh_elliptic_curves_totally_real_cm_v6.pdf` and `grh_elliptic_curves_totally_real_cm_v6.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
