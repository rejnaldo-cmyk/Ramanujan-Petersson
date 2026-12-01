import RP.LimitChallenge

open scoped BigOperators

universe u v

namespace RP.Challenge

/-- Sum of ordered words of length n containing j copies of Y.
    Recursion by the first letter; no commutation is imposed. -/
def schurCoeff {R : Type u} [Ring R] (X Y : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => X * schurCoeff X Y n 0
  | n + 1, j + 1 => X * schurCoeff X Y n (j + 1) + Y * schurCoeff X Y n j

/-- Support at offset at least j, using natural indices to avoid truncated subtraction. -/
def matrixOffset {d : ℕ} (j : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ a b : Fin d, b.val < a.val + j → M a b = 0

def MatrixOffsetProduct : Prop :=
  ∀ (d p q : ℕ) (X Y : Matrix (Fin d) (Fin d) ℂ),
    matrixOffset p X → matrixOffset q Y → matrixOffset (p + q) (X * Y)

def SchurCoeffOffset : Prop :=
  ∀ (d : ℕ) (X Y : Matrix (Fin d) (Fin d) ℂ),
    matrixOffset 0 X → matrixOffset 1 Y →
    ∀ n j, matrixOffset j (schurCoeff X Y n j)

def SchurTopWordVanishes : Prop :=
  ∀ (k : ℕ) (X Y : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ),
    matrixOffset 0 X → matrixOffset 1 Y →
    ∀ n, Y * schurCoeff X Y n k = 0

/-- Truncation at k+1 is justified by vanishing of the omitted Y term. -/
def SchurTruncatedExpansion : Prop :=
  ∀ (R : Type u) [Ring R] (X Y : R) (k : ℕ),
    (∀ n, Y * schurCoeff X Y n k = 0) →
    ∀ n, (X + Y) ^ n = ∑ j ∈ Finset.range (k + 1), schurCoeff X Y n j

/-- Pascal recursion proves the exact binomial coefficient bound. -/
def SchurCoefficientNorm : Prop :=
  ∀ (R : Type u) [NormedRing R] (X Y : R) (C : ℝ),
    ‖(1 : R)‖ ≤ 1 → ‖X‖ ≤ 1 → ‖Y‖ ≤ C → 0 ≤ C →
    ∀ n j, ‖schurCoeff X Y n j‖ ≤ (n.choose j : ℝ) * C ^ j

/-- Quantitative power estimate in a genuine normed ring, conditional only
    on the stated norm bounds and algebraic truncation. -/
def SchurTruncatedNorm : Prop :=
  ∀ (R : Type u) [NormedRing R] (X Y : R) (B : ℝ) (k : ℕ),
    ‖(1 : R)‖ ≤ 1 → ‖X‖ ≤ 1 → ‖Y‖ ≤ B + 1 → 0 ≤ B →
    (∀ n, Y * schurCoeff X Y n k = 0) →
    ∀ n, ‖(X + Y) ^ n‖ ≤ schurEnvelope (k + 1) n B

/-- Coefficients commute with ring homomorphisms, without any continuity
    or isometry assumption. -/
def SchurCoeffMap : Prop :=
  ∀ (R : Type u) (S : Type v) [Ring R] [Ring S] (f : R →+* S) (X Y : R) (n j : ℕ),
    f (schurCoeff X Y n j) = schurCoeff (f X) (f Y) n j

/-- The exact paper envelope for an upper-triangular decomposition mapped
    into a normed operator algebra. The choice of an orthonormal Schur basis
    and the operator-norm estimates for that decomposition are separate. -/
def SchurMatrixTransport : Prop :=
  ∀ (R : Type u) [NormedRing R] (k : ℕ)
    (f : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ →+* R)
    (X Y : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (B : ℝ),
    matrixOffset 0 X → matrixOffset 1 Y →
    ‖(1 : R)‖ ≤ 1 → ‖f X‖ ≤ 1 → ‖f Y‖ ≤ B + 1 → 0 ≤ B →
    ∀ n, ‖(f (X + Y)) ^ n‖ ≤ schurEnvelope (k + 1) n B

end RP.Challenge
