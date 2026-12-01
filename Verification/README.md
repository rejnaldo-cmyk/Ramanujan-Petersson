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
Challenge defines propositions; Solution supplies candidate proofs. Audit imports the solution, checks declaration types and prints transitive axioms. The CI allowlist is propext, Classical.choice and Quot.sound. Build and audit success refer only to the named declarations, not to the arithmetic theorem. Any unproved mathematical import must remain explicit in the dependency ledger. Lean/mathlib v4.19.0 and transitive package revisions are pinned in lean-toolchain and lake-manifest.json. The initial three declarations passed CI and the axiom audit at commit 9e743033 (run 46463176179). OperatorChallenge and OperatorSolution specify a conditional extraction step, checked in run 46468583747 at commit bd100292. EnergyChallenge and EnergySolution passed compilation and the axiom audit in run 46479340524 at commit 3b6a835. OrbitChallenge and OrbitSolution passed compilation and the axiom audit in run 46495124139 at commit 2f337b1. LimitChallenge and LimitSolution passed compilation and axiom audit in run 46496442196 at commit ffaf054. CyclicChallenge and CyclicSolution add six candidates using finite cyclic averaging to eliminate the invariant-reference-norm assumption in eigenpair extraction. Matrix Schur growth and the distinct Hermitian metric existence theorem remain open formal obligations; so does the full arithmetic realization.

## Evidence
For each authorized node record the manuscript label, formal declaration if any, exact hypotheses, dependencies, cold replay report, adversarial results, source commit, toolchain, CI run link and reviewer decision. Status is initially pending. Never automatically assign L5 or LEAN-CHECKED from a green build. See ledger.json for the baseline inventory.

## External imports
Deligne 1969, §§2–4 (especially 4.8–4.9): comparison, congruence and specialization. Deligne 1980, Corollary 3.3.6 and §3.7.1: purity. These are separate mathematical obligations for the full formal proof. They are not introduced as new assumptions in the Lean code.

## Gelfand route

CyclicChallenge and CyclicSolution passed compilation and axiom audit in run 46505018847 at commit a85464a. The Gelfand route is a separate candidate route to RP-OP@4, using `spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius` from Mathlib v4.19.0, with continuity representatives and completeness explicit. It does not assert the Schur polynomial estimate or finite-dimensional spectral adapter, nor does the eigenpair conclusion alone establish the full spectrum bound on arbitrary infinite-dimensional Banach spaces. L5 authorization remains separate.

## Finite-dimensional spectral adapter

The Gelfand modules passed compilation and axiom audit in run 46509289223 at commit 26bb618. SpectralChallenge and SpectralSolution add three candidates to bridge the actual algebraic spectrum with continuous endomorphisms and derive unimodularity of the inverse. The final candidate is a finite-dimensional spectral-radius statement, not merely an eigenpair assertion. It uses `Module.End.toContinuousLinearMap`, `AlgEquiv.spectrum_eq`, `FiniteDimensional.complete` and `Module.End.hasEigenvalue_iff_mem_spectrum` from Mathlib v4.19.0. No equality of radii to one is assumed in dimension zero. No new L5 authorization is made.

## Conditional Hecke normalization

The manuscript v4, subsection Completion by bilateral energy, uses F V = r² I, T = F + D V, finite order and commutation of D, purity at r and an eigenpair for T. HeckeChallenge and HeckeSolution split the algebraic normalization into five explicit candidate propositions. They do not prove the geometric or arithmetic hypotheses. All five are pending and depend where indicated on the finite-dimensional spectral adapter, whose repair is separately being checked in run 46612975152. No L5 authorization is made.

## Replay of spectral adapter and Hecke repair

Run 46612975152 at f1c5319 passed both compilation and individual transitive axiom checks for all 34 declarations; the ledger now records the three spectral-adapter declarations as LEAN-CHECKED. Run 46613570538 at c1f4ca6 failed at HeckeSolution.lean line 92 (rewrite did not match ENNReal.ofReal of a norm). The repair uses an explicitly typed application of ENNReal.coe_nnreal_eq and transitivity, without changing challenge statements or CI policy. The five Hecke declarations remain pending. No new L5 authorization.

## Semantic audit and exact hypothesis adapter — 2026-12-01

Run 46616467786 at 173c369 passed all 39 individual axiom checks. The semantic audit is archived in `SemanticAudit_2026-12-01.md`. The original RP-OP@4 dependency on RP-METRIC@4 is retained; `route_selection` in ledger.json records a distinct OR alternative using the Gelfand route. PaperExactChallenge and PaperExactSolution add a biconditional and a theorem with the manuscript's exact spectral hypotheses. Both remain candidates until successful compilation and individual axiom checks. No change to frozen manuscript, previous Challenge/Solution files, toolchain or CI policy. No L5 authorization.

## Exact hypotheses replay and quantitative Schur core

Run 46621043202 at 2885440 passed all 41 individual axiom checks. The exact-hypothesis Gelfand route is now LEAN-CHECKED in its named scope. The original metric route and manuscript L5 gates remain unchanged. SchurChallenge and SchurSolution introduce eight candidate statements: recursive noncommutative coefficients, matrix offset multiplication/support, top-term vanishing, exact truncation, binomial norm control and transport into a normed ring. The target envelope is the existing schurEnvelope with dimension k+1. The proof does not yet construct a unitary Schur basis from spectral hypotheses, verify the Hermitian operator norm of the diagonal part, or transfer both A and A inverse via that basis. No manuscript-level Schur certification is claimed.

## Orthonormal Schur adapter

Run 46624058845 at dcf1762 passed all 49 individual axiom checks. The index type repair explicitly uses Fin d and its natural value in matrixOffset. The Schur coefficient recursion and transport retain the exact binomial envelope. The five SchurBasis candidates use actual Hilbert-space continuous operator norms and the algebra equivalence from orthonormal coordinates; Gram-Schmidt preserves initial spans, while triangular diagonal entries are proved spectral by the determinant. This does not yet assert existence of a full invariant flag or the full Schur lemma, nor does it imply L5.
