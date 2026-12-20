# Cryptographic Timestamp Proof — paper_grh-elliptic-curves-totally-real-cm (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_grh-elliptic-curves-totally-real-cm (v2)`
- **Proof Package Generated:** `2026-12-20 14:23:42 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `68fd4655fb636df55a9896e82869b2131e758b4e8a6f106d8b87458857143728`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 14:23:35 UTC** (signed by DigiCert, serial `0x6FAF226FA9560987FE3FA31F38C9CE0D`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 14:23 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `grh_elliptic_curves_totally_real_cm_v2.pdf` | 587,280 | `f7184328f5f047c78ab849bf934c7bcb5cb42182c45563a81afeb7b02b3fab99` |
| `grh_elliptic_curves_totally_real_cm_v2_source.zip` | 23,085 | `e94d50170ac301f8cde82f34d07c16e7bfe2fff27b54486faf9e23f59d504fee` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `68fd4655fb636df55a9896e82869b2131e758b4e8a6f106d8b87458857143728`) at **`2026-12-20 14:23:35 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `grh_elliptic_curves_totally_real_cm_v2.pdf.tsr` certifies `grh_elliptic_curves_totally_real_cm_v2.pdf` (SHA-256 `f7184328f5f047c78ab849bf934c7bcb5cb42182c45563a81afeb7b02b3fab99`) at **`2026-12-20 14:23:35 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `68fd4655fb636df55a9896e82869b2131e758b4e8a6f106d8b87458857143728`) — **Pending Bitcoin confirmation — submitted 2026-12-20 14:23 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `grh_elliptic_curves_totally_real_cm_v2.pdf.ots` certifies `grh_elliptic_curves_totally_real_cm_v2.pdf` (SHA-256 `f7184328f5f047c78ab849bf934c7bcb5cb42182c45563a81afeb7b02b3fab99`) — **Pending Bitcoin confirmation — submitted 2026-12-20 14:23 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25454102
- **GitHub:** https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25454102`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `grh_elliptic_curves_totally_real_cm_v2.pdf` and `grh_elliptic_curves_totally_real_cm_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
