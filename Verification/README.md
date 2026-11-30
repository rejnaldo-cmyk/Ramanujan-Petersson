# Unified mathematical verification — initial implementation

Baseline: manuscript v4, reference date 2026-11-29. This is a staged implementation of the unified architecture, not a certificate. Scientific claims and verification records remain separate.

## Workflow
1. STATE: freeze the exact theorem, hypotheses, normalization and source label.
2. DISCOVERY: write candidate proofs in a separate module or development branch.
3. FREEZE: identify the candidate by version and commit; never silently replace it.
4. VERIFICATION: cold replay independently of the discovery argument.
5. ADVERSARIAL: test edge cases, counterexamples and import hypotheses.
6. REPAIR: version a failed node; invalidate all dependent authorizations until replay.
7. INTEGRATION: resolve the AND/OR dependency graph and verify all interfaces.
8. AUTHORIZATION: L5 is a separate mathematical decision requiring completed prerequisites; LEAN-CHECKED requires successful kernel checking of the exact statement, transitive axiom audit and an identified commit.

## Gates for this repository
| Gate | Check |
|---|---|
| V1 | Algebra, notation, scaling, formulas |
| V2 | Domain, quantifiers, hypotheses |
| V3 | External imports, exact reference and adapter |
| V4 | Relevant computations, when applicable |
| V5 | Adversarial counterexamples |
| V6 | Boundary and degenerate cases |
| V7 | Dependency closure, AND/OR branches |
| V8 | Exact correspondence between statement and target |
| V9 | Global integration and no unresolved proof obligations |

Each applicable gate must carry evidence tied to a version and commit; inapplicable gates require a reason. No gate is passed merely by writing code or a ledger.

## Lean scope
Challenge defines propositions; Solution supplies candidate proofs. Audit imports the solution, checks declaration types and prints transitive axioms. The CI allowlist is propext, Classical.choice and Quot.sound. Build and audit success refer only to the named declarations, not to the arithmetic theorem. Any unproved mathematical import must remain explicit in the dependency ledger. Lean/mathlib v4.19.0 and transitive package revisions are pinned in lean-toolchain and lake-manifest.json. The initial three declarations passed CI and the axiom audit at commit 9e743033 (run 46463176179). OperatorChallenge and OperatorSolution specify a conditional extraction step, checked in run 46468583747 at commit bd100292. EnergyChallenge and EnergySolution passed compilation and the axiom audit in run 46479340524 at commit 3b6a835. OrbitChallenge and OrbitSolution passed compilation and the axiom audit in run 46495124139 at commit 2f337b1. LimitChallenge and LimitSolution introduce five candidates for the finite-to-asymptotic argument and a scalar polynomial majorant of the exact Schur envelope. They use Mathlib v4.19.0 `tendsto_pow_const_mul_const_pow_of_lt_one` and `Nat.choose_le_pow`. Actual matrix growth, construction of the D-invariant reference product, infinite Hermitian metric and full spectral hypotheses remain separate obligations; none is asserted as proved by the new modules.

## Evidence
For each authorized node record the manuscript label, formal declaration if any, exact hypotheses, dependencies, cold replay report, adversarial results, source commit, toolchain, CI run link and reviewer decision. Status is initially pending. Never automatically assign L5 or LEAN-CHECKED from a green build. See ledger.json for the baseline inventory.

## External imports
Deligne 1969, §§2–4 (especially 4.8–4.9): comparison, congruence and specialization. Deligne 1980, Corollary 3.3.6 and §3.7.1: purity. These are separate mathematical obligations for the full formal proof. They are not introduced as new assumptions in the Lean code.
