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

The [thirty-nine declarations](https://github.com/rejnaldo-cmyk/Ramanujan-Petersson/actions/runs/46616467786) passed compilation and transitive axiom audit at commit `173c369`, including `finiteDimensionalExtraction` and the conditional Hecke estimate. The [semantic audit](Verification/SemanticAudit_2026-12-01.md) distinguishes checked proof steps, conditional statements and alternative proofs from complete manuscript theorems. Two new [paper-exact statements](RP/PaperExactChallenge.lean) and [candidate proofs](RP/PaperExactSolution.lean) address the original spectral-radius hypotheses; their CI status is pending. The separate explicit Schur estimate, Hermitian metric existence, arithmetic realization and full Ramanujan–Petersson remain obligations.

## Local build
Install Elan and Git, then run:
```sh
lake exe cache get
lake build
lake env lean Verification/Audit.lean
```
For the manuscript, run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice from `Manuscript/v4`.

### Conditional arithmetic normalization

The new [Hecke statements](RP/HeckeChallenge.lean) and [candidate proofs](RP/HeckeSolution.lean) formalize the algebraic deduction from the supplied congruence and purity identities to the Hecke bound at a positive real weight. They depend on the checked finite-dimensional spectral adapter. The modular forms, cohomological realization, comparison, congruence and purity themselves are NOT formalized by these statements. Run 46613570538 failed on the conversion from the complex norm to ENNReal in `HeckeSolution.lean`; the conversion has been replaced by an explicit typed equality chain. The five Hecke declarations passed compilation and individual axiom checks in run 46616467786 and are now recorded as LEAN-CHECKED, with their conditional scope preserved.
