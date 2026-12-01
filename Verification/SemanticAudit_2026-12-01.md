# Semantic audit of the operatorial and conditional arithmetic modules

Date: 2026-12-01. Manuscript v4 LaTeX blob: f38c4b250ac17ff8fa47c203a372c9f53e6c9ac0. The v4.1 publication branch has identical document body (authorship/license metadata differ). Sources reviewed: f1c53199a552041dd75cfe23abf0e04dedff2034 for the original 34; 173c36944fbf8c6033865e4a928ceca93f460080 for the additional five. Run 46612975152 (job 142522647320) and run 46616467786 (job 142534749380) passed compilation and individual transitive axiom audits. Allowlist: Classical.choice, Quot.sound, propext. No sorryAx dependency reported. The sixteen original Challenge/Solution source files are unchanged between these two commits, as established by commit comparison. This is a source review and review of CI evidence, not an independently rerun local kernel build or external referee report.

## Semantic correspondence

The entries below are named RP.Solution declarations. Direct = specific step, Auxiliary = formal helper, Conditional = supplied hypotheses not discharged by this statement, Alternative = valid variant or route. None of these labels automatically authorizes a manuscript-level theorem.

| Declaration | Manuscript location | Classification / limitation |
|---|---|---|
| scalarBound | Remark after op, line 70 | Direct scalar inequality; no triangularization |
| eigenvalueCancellation | op proof, line 67 | Direct |
| limitRemoval | op proof, line 67 | Direct |
| gaugeEigenvalueBound | op proof | Conditional adapted gauge |
| metricEigenvalueBound | op proof | Conditional gauge existence for each b |
| windowForward | finite proof, line 82 | Auxiliary |
| windowBackward | finite proof | Auxiliary |
| weightAdjacency | finite proof | Direct weight shift |
| energyCenter | finite proof | Direct |
| energyShifts | finite proof | Direct boundary inequalities after multiplication by r |
| orbitShift | finite proof | Direct integer-power shift |
| orbitCenter | finite proof | Direct |
| orbitInvariant | finite proof | Direct, D-isometric norm supplied |
| orbitHomogeneity | finite proof | Direct quadratic homogeneity |
| orbitAddBound | finite proof | Alternative squared triangle inequality |
| orbitFiniteBound | finite | Conditional boundary power estimates and invariant norm; eigenpair not matrix certificate |
| polynomialTail | finite proof | Direct fixed polynomial versus geometric decay |
| orbitLimitBound | finite proof | Conditional weighted boundary decay |
| orbitPolynomialBound | finite proof | Conditional polynomial power bound |
| schurEnvelopePolynomial | schur, lines 36–42 | Auxiliary scalar envelope; no matrix estimate |
| orbitSchurBound | finite | Conditional exact Schur bound |
| cyclicInvariant | metric proof, lines 55–57 | Direct cyclic reindexing on a function |
| cyclicCenter | metric proof | Direct central summand; not positive Hermitian form construction |
| cyclicLiftBound | metric/finite proof | Auxiliary transfer under commutation |
| orbitStepBounds | finite proof | Direct operator step bounds, supplied boundary estimates |
| cyclicFiniteBound | finite | Alternative unnormalized cyclic energy; eigenpair bound conditional on boundary growth |
| cyclicSchurBound | finite | Conditional Schur power bounds; cyclic averaging eliminates assumed isometry |
| gelfandPowerBound | alternative to schur for limit | Alternative eventual exponential bound from Mathlib |
| continuousPowerBridge | alternative op route | Auxiliary actual powers |
| gelfandBoundaryBound | alternative op route | Alternative eventual common squared boundary estimate |
| cyclicGelfandBound | alternative op route | Alternative Banach eigenpair bound; not whole infinite-dimensional spectrum |
| spectrumRadiusBound | notation and op | Direct actual algebraic spectral radius |
| inverseUnimodular | metric proof | Auxiliary reciprocal eigenvalue argument |
| finiteDimensionalExtraction | op, lines 63–67 | Alternative complete spectral conclusion assuming unimodularity; exact hypA adapter separately required |
| scaleAutomorphism | normalized, lines 138–140 | Direct construction of s^-1 F and s F^-1, general nonzero complex s |
| congruenceInverse | congruence/normalized | Direct FV=s²I implies V=s²F^-1 given F invertible; does not prove geometric congruence |
| normalizedPurity | lines 116–117, 142 | Direct transport of supplied purity through scalar normalization; no arithmetic purity proof |
| heckeFromCongruence | main proof, lines 137–143 | Conditional eigenpair bound; general complex s, all cohomological inputs supplied |
| heckeRealWeightBound | main proof | Conditional positive real weight bound; no formal definition of cusp forms or identification of a_p(f) |

## Definitions and constants

The parameter called r in the energy code is b^-2, not the positive Frobenius weight r in section 3. Natural subtraction in bilateralWeight is truncated, so the two exponents add to |i-L|. The inclusive index range is 0 through 2L. Integer powers are powers of genuine linear equivalences. The boundary B in orbitFiniteBound and cyclicFiniteBound denotes a bound on squared boundary powers; it is not the manuscript's B=max(||A||,||A^-1||) in the Schur lemma. The certified squared eigenpair inequality yields the exact first numerical bound for a supplied B after taking square roots; the complete positive matrix statement is not yet formalized. For a Hermitian reference norm, unnormalized cyclic energy is q times the energy for the manuscript's averaged product. Arbitrary normed spaces need not be Hermitian. The scalar Schur envelope exactly matches the sum in the paper. Its polynomial majorant is not a proof of the matrix estimate. The spectral radius is Mathlib's actual supremum of norms over algebraic spectrum.

For the Hecke module, F and D are genuine linear equivalences, V and T are endomorphisms. Purity is expressed for actual spectrum. FV=s²I suffices algebraically once F is invertible; the paper also supplies VF=s²I. The theorem is conditional and homogeneous in nonzero complex s, then specialized to positive real r. The identity T=s(A+DA^-1) and the eigenpair scaling are used explicitly. No character, prime, modular weight, Fourier coefficient, l-adic sheaf, or comparison theorem is defined by this interface. The arithmetic bound follows only after establishing those inputs.

## Unresolved coverage and action

D1: Hermitian metric construction, convergence and Loewner inequalities remain open formal obligations.
D2: Actual Schur power estimate remains open.
D3: The source review verifies mathematical equivalence of the two radii inequalities and unimodularity (reciprocal eigenvalues); new PaperExact declarations are candidates, not checked by the above runs.
D4: Positive Hermitian matrix and both quantitative inequalities in finite are not jointly formalized.
D5: Original AND dependency must be retained and the Gelfand alternative recorded as an OR route. This integration does not authorize L5.
Other manuscript results and arithmetic imports remain outside this audit.

## Gates

Use the repository's fixed gate definitions in Verification/README.md (V1 algebra/scaling, V2 hypotheses, V3 imports, V4 computations, V5 adversarial, V6 boundary cases, V7 dependency closure, V8 correspondence, V9 integration). The semantic review supports the exact scoped declarations; full manuscript-node gate authorizations remain pending. No new L5 authorizations are made. No independent external referee review or new local replay is claimed.
