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

The [sixteen initial declarations](https://github.com/rejnaldo-cmyk/Ramanujan-Petersson/actions/runs/46495124139) passed compilation and the transitive axiom audit at commit `2f337b1`. The orbit modules prove the squared finite eigenpair bound with a supplied invariant reference norm and boundary power bounds. The new [limit statements](RP/LimitChallenge.lean) and [candidate proofs](RP/LimitSolution.lean) give the two-stage limit, polynomial decay and a scalar majorant of the exact Schur envelope; their CI status is pending. Actual matrix Schur growth, invariant reference norm construction, Hermitian metric existence, cohomological realization and complete Ramanujan–Petersson remain separate obligations.

## Local build
Install Elan and Git, then run:
```sh
lake exe cache get
lake build
lake env lean Verification/Audit.lean
```
For the manuscript, run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice from `Manuscript/v4`.
