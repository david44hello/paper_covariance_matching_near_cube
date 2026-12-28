<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved. Six require cited results from the literature as explicit hypotheses. The three inputs are listed below. There are no custom Lean axioms.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean checked the proofs of all fourteen statements. | Passed |
| nanoda | An independent proof checker checked the exported proofs. | Passed |
| Comparator | The proved theorems match the separately stated Lean declarations. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_covariance_matching_near_cube/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# A Convex Body Almost Equal to a High-Dimensional Cube Can Be Almost Disjoint from Every Parallelepiped with the Same Covariance

Dave Goel

The [paper and its links](https://github.com/david44hello/paper_covariance_matching_near_cube) are on the front page of this repository.

## Results and assumptions

The formalization treats probability densities relative to Lebesgue measure. It uses their upper semicontinuous log-concave representatives. On the cube the paper’s relative density is the Lebesgue density multiplied by the cube volume.

* Theorem A, Theorems 11.1, 13.1, 15.1 and 16.1, Propositions 14.1 and 15.2, and Corollary 15.3 are proved without additional hypotheses from the literature.
* Theorems 1.1–1.4 use the transport and Poincaré estimates below. Theorems 1.5 and 12.1 also use the local entropy estimate for even laws.

These three cited results are explicit hypotheses. They are not proved here. The solution declares no additional axioms.

| Hypothesis | Precisely what is used |
| --- | --- |
| `Paths.Projection41` | The centered transport cost and optimal midpoint domination of [Goel, Lemma 4.1](https://doi.org/10.5281/zenodo.25675795) for uniform laws on compact convex sections with nonempty interior inside the cube, indexed by an open interval, with any common covariance bound over the chord. |
| `PoincareApplication.Poincare` | The dimension-free Poincaré inequality of [Song and Zhang, Theorem 6.1, version 3](https://arxiv.org/abs/2610.01447v3), in covariance-normalized form for compactly supported continuously differentiable tests. |
| `Escape.LocalTV` | The lower bound on the entropy gap for even laws near centered parallelepipeds in [Goel, Theorem 1.1](https://doi.org/10.5281/zenodo.25678434). |

The [claim map](CLAIM_MAP.tsv) lists each of the fourteen statements, including the separately named Theorem A. The [reading guide](WHAT_TO_READ.md) explains the definitions, proof routes and scope. The package covers these results. The broader definitions for singular probability measures, some unnumbered observations such as the comparison with translates, and all six numbered lemmas are outside the comparison.

## How to verify

Use the Lean toolchain in `lean-toolchain` and the dependencies pinned in `lake-manifest.json`. With Elan installed, run the following from this directory.

```sh
./scripts/check.sh
```

This builds `RegistrySolution`, prints the declarations and their axioms, and runs Lake Comparator against `RegistryChallenge.lean`. A successful comparison ends with `Your solution is okay!` The challenge is the statement-only input. Its proof placeholders are separate from the solution library.

Copyright © Dave Goel 2026–now. New material is licensed under CC-BY-NC-SA-4.0. See [source credits and third-party terms](THIRD_PARTY.md).
