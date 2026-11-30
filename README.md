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

The [twenty-seven initial declarations](https://github.com/rejnaldo-cmyk/Ramanujan-Petersson/actions/runs/46505018847) passed compilation and the transitive axiom audit at commit `a85464a`. The cyclic modules remove the invariant-norm assumption in eigenpair extraction. The new [Gelfand statements](RP/GelfandChallenge.lean) and [candidate proofs](RP/GelfandSolution.lean) seek the eigenpair bound directly from the spectral radii of continuous representatives of A and A inverse, on a complex Banach space. Their CI status is pending. The separate explicit Schur estimate, finite-dimensional spectral adapter, Hermitian metric existence theorem, cohomological realization and complete Ramanujan–Petersson remain obligations.

## Local build
Install Elan and Git, then run:
```sh
lake exe cache get
lake build
lake env lean Verification/Audit.lean
```
For the manuscript, run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice from `Manuscript/v4`.
