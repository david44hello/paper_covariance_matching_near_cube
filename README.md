# A Convex Body Almost Equal to a High-Dimensional Cube Can Be Almost Disjoint from Every Parallelepiped with the Same Covariance

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/HDXSQ.FCQJP  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25678900  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25678899

## Abstract

Let d be the infimum of the total variation distances from a centered full-dimensional log-concave law on R^n to the uniform laws on centered parallelepipeds, and let d_c be the infimum over those parallelepipeds only whose uniform law has the same covariance as the given law. We show that d_c ≤ C √n d min(n, log(e/d)) with an absolute constant C, and that this order is sharp up to the trivial bound d_c ≤ 1. In particular there are origin-symmetric convex bodies with d → 0 and d_c → 1 as n → ∞. They almost coincide with a parallelepiped and are almost disjoint from every centered parallelepiped with the same covariance. When √n d log(1/d) tends to a positive limit b and d → 0, we express the largest possible limit of d_c by a variational formula for Gaussian vectors. For b ≤ 1 this limit is 1 - E exp(-b|g|/(2√3)) with a standard normal variable g. It is attained by cubes without two suitable opposite caps. We characterize all sequences that attain it. The entropy of these laws exceeds that of a uniform parallelepiped with the same covariance by at least (2/5 - o(1)) d log(1/d), and the constant 2/5 is sharp. The second moment estimates behind these results also solve an extremal problem in the cube [-1, 1]^n for n ≥ 2. Among all convex bodies that fill a given, sufficiently small fraction of the cube, exactly the centered strips {|x_i ± x_j| ≤ s} along a diagonal of a coordinate square have the largest trace of the covariance matrix. The threshold for the fraction does not depend on the dimension, no symmetry is assumed, and we prove stability with sharp powers. If the covariance matrix of a centered log-concave law is a multiple of the identity, then its total variation distance to a given centered cube with the same covariance is comparable to its probability of lying outside that cube.

## Contents

- `paper/covariance_matching_near_cube_v1.pdf`: the paper (v1, 37 pages).
- `paper/covariance_matching_near_cube_v1.tex`: its LaTeX source.
- `lean/`: placeholder folder (will hold the Lean proof of this paper when available).
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 07:50:33 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981811** (`2026-12-27 07:59:26 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
