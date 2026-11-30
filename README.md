# Ramanujan-Petersson

An operatorial proof of the Ramanujan–Petersson bound for holomorphic cusp forms, with positive spectral certificates and separation-free amplification.

## Manuscript
- [Version 4 PDF](Manuscript/v4/paper.pdf) — reference date 29 November 2026.
- [Version 4 LaTeX](Manuscript/v4/paper.tex)
- [Version 3 PDF](Manuscript/v3/paper.pdf)
- [Version history and checksums](Manuscript/README.md)

The original root PDFs are retained to preserve existing links.

## Formal verification
- [Frozen Lean statements](RP/Challenge.lean)
- [Candidate Lean proofs](RP/Solution.lean)
- [Dependency ledger](Verification/ledger.json)
- [Verification protocol](Verification/README.md)
- [CI configuration](.github/workflows/verify.yml)

The [twenty-one initial declarations](https://github.com/rejnaldo-cmyk/Ramanujan-Petersson/actions/runs/46496442196) passed compilation and the transitive axiom audit at commit `ffaf054`. The limit modules establish the two-stage limit under supplied power bounds and an invariant reference norm. The new [cyclic statements](RP/CyclicChallenge.lean) and [candidate proofs](RP/CyclicSolution.lean) use finite cyclic averaging to remove the invariant-norm hypothesis from the finite and asymptotic eigenpair bounds. Their CI status is pending. Actual matrix Schur growth, the separate Hermitian metric existence theorem, cohomological realization and complete Ramanujan–Petersson remain obligations.

## Local build
Install Elan and Git, then run:
```sh
lake exe cache get
lake build
lake env lean Verification/Audit.lean
```
For the manuscript, run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice from `Manuscript/v4`.
