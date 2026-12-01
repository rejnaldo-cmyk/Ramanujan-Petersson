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

The [thirty-one initial declarations](https://github.com/rejnaldo-cmyk/Ramanujan-Petersson/actions/runs/46509289223) passed compilation and the transitive axiom audit at commit `26bb618`. The Gelfand modules prove the eigenpair bound under the spectral-radius assumptions on continuous representatives. The new [spectral statements](RP/SpectralChallenge.lean) and [candidate proofs](RP/SpectralSolution.lean) target the actual finite-dimensional algebraic spectral radius from unimodularity and finite order, using the canonical algebra equivalence between linear and continuous linear endomorphisms. CI is pending. The separate explicit Schur estimate, Hermitian metric existence theorem, arithmetic realization and full Ramanujan–Petersson remain obligations.

## Local build
Install Elan and Git, then run:
```sh
lake exe cache get
lake build
lake env lean Verification/Audit.lean
```
For the manuscript, run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice from `Manuscript/v4`.

### Conditional arithmetic normalization

The new [Hecke statements](RP/HeckeChallenge.lean) and [candidate proofs](RP/HeckeSolution.lean) formalize the algebraic deduction from the supplied congruence and purity identities to the Hecke bound at a positive real weight. They depend on the pending finite-dimensional spectral adapter. The modular forms, cohomological realization, comparison, congruence and purity themselves are NOT formalized by these statements. Run 46612975152 is the separate verification of the spectral repair; no new LEAN-CHECKED claims are made here.
