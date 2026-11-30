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

The [ten initial declarations](https://github.com/rejnaldo-cmyk/Ramanujan-Petersson/actions/runs/46479340524) passed compilation and the transitive axiom audit at commit `3b6a835`. The operatorial modules establish conditional eigenvalue extraction; the finite energy modules establish the scalar window and exact boundary shifts. The new [orbit statements](RP/OrbitChallenge.lean) and [candidate proofs](RP/OrbitSolution.lean) lift these results to actual integer powers of linear automorphisms, with a squared finite eigenpair bound conditional on an invariant reference norm and a supplied boundary bound. Their CI status is pending. The Hermitian metric construction, Schur growth, cohomological realization and complete Ramanujan–Petersson theorem are not represented as checked Lean theorems.

## Local build
Install Elan and Git, then run:
```sh
lake exe cache get
lake build
lake env lean Verification/Audit.lean
```
For the manuscript, run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice from `Manuscript/v4`.
