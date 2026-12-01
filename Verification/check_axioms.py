"""Check the transitive axiom report for the explicitly scoped formal claims."""
import re
import sys
from pathlib import Path

allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = [
    "RP.Solution.scalarBound",
    "RP.Solution.eigenvalueCancellation",
    "RP.Solution.limitRemoval",
    "RP.Solution.gaugeEigenvalueBound",
    "RP.Solution.metricEigenvalueBound",
    "RP.Solution.windowForward",
    "RP.Solution.windowBackward",
    "RP.Solution.weightAdjacency",
    "RP.Solution.energyCenter",
    "RP.Solution.energyShifts",
    "RP.Solution.orbitShift",
    "RP.Solution.orbitCenter",
    "RP.Solution.orbitInvariant",
    "RP.Solution.orbitHomogeneity",
    "RP.Solution.orbitAddBound",
    "RP.Solution.orbitFiniteBound",
    "RP.Solution.polynomialTail",
    "RP.Solution.orbitLimitBound",
    "RP.Solution.orbitPolynomialBound",
    "RP.Solution.schurEnvelopePolynomial",
    "RP.Solution.orbitSchurBound",
    "RP.Solution.cyclicInvariant",
    "RP.Solution.cyclicCenter",
    "RP.Solution.cyclicLiftBound",
    "RP.Solution.orbitStepBounds",
    "RP.Solution.cyclicFiniteBound",
    "RP.Solution.cyclicSchurBound",
    "RP.Solution.gelfandPowerBound",
    "RP.Solution.continuousPowerBridge",
    "RP.Solution.gelfandBoundaryBound",
    "RP.Solution.cyclicGelfandBound",
    "RP.Solution.spectrumRadiusBound",
    "RP.Solution.inverseUnimodular",
    "RP.Solution.finiteDimensionalExtraction",
    "RP.Solution.scaleAutomorphism",
    "RP.Solution.congruenceInverse",
    "RP.Solution.normalizedPurity",
    "RP.Solution.heckeFromCongruence",
    "RP.Solution.heckeRealWeightBound",
    "RP.Solution.spectralRadiiIffUnimodular",
    "RP.Solution.operatorialExtractionPaperExact",
    "RP.Solution.matrixOffsetProduct",
    "RP.Solution.schurCoeffOffset",
    "RP.Solution.schurTopWordVanishes",
    "RP.Solution.schurTruncatedExpansion",
    "RP.Solution.schurCoefficientNorm",
    "RP.Solution.schurTruncatedNorm",
    "RP.Solution.schurCoeffMap",
    "RP.Solution.schurMatrixTransport",
    "RP.Solution.gramSchmidtFlag",
    "RP.Solution.triangularDiagonalSpectrum",
    "RP.Solution.triangularRemainder",
    "RP.Solution.orthonormalDiagonalNorm",
    "RP.Solution.orthonormalSchurBound",
]
report = Path(sys.argv[1]).read_text(encoding="utf-8")
for name in expected:
    pattern = (
        r"'" + re.escape(name)
        + r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    )
    match = re.search(pattern, report)
    if match is None:
        raise SystemExit(f"Missing axiom report: {name}")
    used = {a.strip() for a in (match.group(1) or "").split(",") if a.strip()}
    if not used <= allowed:
        raise SystemExit(f"Unexpected dependencies for {name}: {used - allowed}")
    print(f"{name}: allowed dependencies {sorted(used)}")
