import RP.SchurChallenge

open scoped BigOperators

universe u

namespace RP.Challenge

/-- Matrix coordinates transported into the original Hilbert space, with
    its original operator norm, not the elementwise or Frobenius matrix norm. -/
noncomputable def orthonormalMatrixOperator {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ E) :
    Matrix (Fin d) (Fin d) ℂ ≃ₐ[ℂ] (E →L[ℂ] E) :=
  (Matrix.toLinAlgEquiv b.toBasis).trans (Module.End.toContinuousLinearMap (𝕜 := ℂ) E)

/-- Orthogonalization preserves every initial span of an ordered basis. -/
def GramSchmidtFlag : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (d : ℕ) (b : Basis (Fin d) ℂ E),
    Module.finrank ℂ E = Fintype.card (Fin d) →
    ∃ g : OrthonormalBasis (Fin d) ℂ E, ∀ j : Fin d,
      Submodule.span ℂ ((g : Fin d → E) '' Set.Iic j) =
        Submodule.span ℂ ((b : Fin d → E) '' Set.Iic j)

/-- Every diagonal entry of an upper triangular matrix is in its actual spectrum. -/
def TriangularDiagonalSpectrum : Prop :=
  ∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ),
    matrixOffset 0 M → ∀ i : Fin d, M i i ∈ spectrum ℂ M

/-- Removing the diagonal of an upper triangular matrix leaves a
    strictly upper triangular remainder. -/
def TriangularRemainder : Prop :=
  ∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ), matrixOffset 0 M →
    matrixOffset 0 (Matrix.diagonal (fun i => M i i)) ∧
    matrixOffset 1 (M - Matrix.diagonal (fun i => M i i))

/-- The diagonal map in an orthonormal basis has operator norm at most one
    when each diagonal scalar has modulus at most one. -/
def OrthonormalDiagonalNorm : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (d : ℕ) (b : OrthonormalBasis (Fin d) ℂ E)
    (z : Fin d → ℂ), (∀ i, ‖z i‖ ≤ 1) →
    ‖orthonormalMatrixOperator b (Matrix.diagonal z)‖ ≤ 1

/-- Exact one-sided Schur estimate once an orthonormal triangular basis exists.
    No assumption about the norm of the diagonal or remainder is supplied. -/
def OrthonormalSchurBound : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (k : ℕ) (b : OrthonormalBasis (Fin (k + 1)) ℂ E)
    (T : E →L[ℂ] E) (B : ℝ),
    matrixOffset 0 ((orthonormalMatrixOperator b).symm T) →
    (∀ z ∈ spectrum ℂ T, ‖z‖ = 1) → ‖T‖ ≤ B → 0 ≤ B →
    ∀ n, ‖T ^ n‖ ≤ schurEnvelope (k + 1) n B

end RP.Challenge
