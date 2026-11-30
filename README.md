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

The initial Lean scope is limited to the scalar simultaneous-triangularization consequence and two elementary steps in the operatorial extraction. The cohomological realization and complete Ramanujan–Petersson theorem are not represented as checked Lean theorems.

## Local build
Install Elan and Git, then run:
```sh
lake update
lake exe cache get
lake build
lake env lean Verification/Audit.lean
```
For the manuscript, run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice from `Manuscript/v4`.
