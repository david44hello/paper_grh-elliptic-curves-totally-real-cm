# Grand Riemann Hypothesis Proven for Elliptic Curves over Totally Real and CM Fields

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

- **Master record (MathPreprints):** https://mathpreprints.org/AUEZH.PCPIE
- **Current public version:** v10 (original v1: December 20, 2026)
- **Zenodo Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25453394
- **Zenodo v10 DOI:** https://doi.org/10.5281/zenodo.25581731
- **Hexagon:** https://hexagonmath.org/2612.05101
- **Cryptographic timestamp proofs:** https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps

[Read the `v10` paper](paper/grh_elliptic_curves_totally_real_cm_v10.pdf) · [`v10` LaTeX source](paper/grh_elliptic_curves_totally_real_cm_v10.tex)

## Abstract

Over number fields other than Q, Hasse-Weil holomorphy and the Grand Riemann Hypothesis for elliptic curves and their symmetric powers have remained open. We prove both conjectures for every elliptic curve, symmetric power, and admissible multi-curve tensor product over a totally real or complex-multiplication (CM) field, and over cyclic-tower and mixed-signature fields (with non-CM curves base-changed from a totally real or CM subfield) with finite Artin twists. We also cover all CM curves, arbitrary CM products over any number field, and isogenous or mixed pairs, where we fix exact endpoint pole orders from Galois invariants. Over every imaginary quadratic field, we realize all unitary Hecke characters through CM elliptic lines and prove holomorphy away from shifted poles, vertical-strip bounds, and the Grand Riemann Hypothesis for all unitary Hecke twists of Artin representations and elliptic symmetric powers. From the GL_2 and GL_3 converse theorems, we prove the strong Artin conjecture in dimensions two and three over every imaginary quadratic field.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/v9/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-12-20-000161` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000161&version=1 registers 2 selected statements, the two analytic implications of parts a and b of Theorem 2.5, on tag https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/v3.01/lean ). 5 of 14 checked statements are proved unconditionally (Lemma 2.6, the local-factor unit property, the CM multiplicity formulas and numerical Clebsch–Gordan check in Section 3.3, and irreducible-character eigenspace vanishing), and 9 (the conditional deductions for Lemma 2.3, Proposition 2.4, parts a and b of Theorem 2.5, Lemma 3.2, Theorem 3.1, Lemma 4.1, and Theorems 4.2 and 4.3) are proved from Chen's estimates, exponential-series identities, half-plane holomorphy and nonvanishing for both sides, completed zeta properties, the stated factorizations and functional equation, the paper's deduction of zeta nonvanishing off the critical line away from the poles, finite Euler-factor identities for the representation and its dual with unitary omitted-place eigenvalues and q >= 2, cited results of OpenAI-ERH, Liu, Goel, Tate, Serre–Tate, Milne, Scholze, Cogdell–Piatetski-Shapiro, and Jacquet–Piatetski-Shapiro–Shalika, standard facts, and intermediate arguments of this paper including the theta estimate and the constructions linking elliptic products, twists, and the Artin candidate to their analytic data, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The actual arithmetic applications are not formalized as stated.

## License

- Manuscript (`paper/`): All rights reserved.
- Lean 4 formalization (`lean/`): Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).


<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v1/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 13:50:53 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980937** (`2026-12-20 14:06:13 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 14:23:35 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980939** (`2026-12-20 14:43:05 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v3/SHA256SUMS.txt) (31 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 16:07:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980952** (`2026-12-20 16:21:22 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v4/SHA256SUMS.txt) (31 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-21 01:06:36 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981000** (`2026-12-21 01:20:49 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v5/SHA256SUMS.txt) (31 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-21 02:38:30 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981009** (`2026-12-21 03:06:20 UTC`)
- **`v6`** — [`timestamps/v6/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v6/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v6/SHA256SUMS.txt`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v6/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-21 12:44:29 UTC` (verified) | Bitcoin (OpenTimestamps): Pending confirmation (submitted to 4 calendars)
- **`v7`** — [`timestamps/v7/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v7/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v7/SHA256SUMS.txt`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v7/SHA256SUMS.txt) (31 files: PDF, TeX source, source archive, supplemental files) | RFC 3161 (DigiCert): `2026-12-22 10:27:35 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981161** (`2026-12-22 10:46:52 UTC`)
- **`v8`** — [`timestamps/v8/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v8/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v8/SHA256SUMS.txt`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v8/SHA256SUMS.txt) (31 files: PDF, TeX source, source archive, supplemental files) | RFC 3161 (DigiCert): `2026-12-22 11:39:13 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981173** (`2026-12-22 12:41:26 UTC`)
- **`v9`** — [`timestamps/v9/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v9/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v9/SHA256SUMS.txt`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v9/SHA256SUMS.txt) (31 files: PDF, TeX source, source archive, supplemental files) | RFC 3161 (DigiCert): `2026-12-22 21:54:30 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981239** (`2026-12-22 22:53:33 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
