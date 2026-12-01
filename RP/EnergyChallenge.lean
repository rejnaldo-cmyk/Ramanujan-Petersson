import RP.OperatorChallenge

open scoped BigOperators

namespace RP.Challenge

/-- A window with indices 0,...,n, including both endpoints. -/
def window (n : ℕ) (w u : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), w i * u i

/-- Geometric weights centered at L, with r = b⁻² in the manuscript. -/
def bilateralWeight (r : ℝ) (L i : ℕ) : ℝ :=
  r ^ (L - i) * r ^ (i - L)

/-- E_{r,L} at center s, with u indexed by all integers. -/
def finiteEnergy (r : ℝ) (L : ℕ) (u : ℤ → ℝ) (s : ℤ) : ℝ :=
  window (2 * L) (bilateralWeight r L) (fun i => u (s + (i : ℤ) - (L : ℤ)))

def WindowForward : Prop :=
  ∀ (r : ℝ) (n : ℕ) (w u : ℕ → ℝ),
    (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ u i) →
    (∀ i, r * w i ≤ w (i + 1)) →
    r * window n w (fun i => u (i + 1)) ≤
      window n w u + r * (w n * u (n + 1))

def WindowBackward : Prop :=
  ∀ (r : ℝ) (n : ℕ) (w u : ℕ → ℝ),
    (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ u i) →
    (∀ i, r * w (i + 1) ≤ w i) →
    r * window n w u ≤
      window n w (fun i => u (i + 1)) + r * (w 0 * u 0)

def WeightAdjacency : Prop :=
  ∀ (r : ℝ) (L i : ℕ), 0 ≤ r → r ≤ 1 →
    r * bilateralWeight r L i ≤ bilateralWeight r L (i + 1) ∧
    r * bilateralWeight r L (i + 1) ≤ bilateralWeight r L i

def EnergyCenter : Prop :=
  ∀ (r : ℝ) (L : ℕ) (u : ℤ → ℝ) (s : ℤ),
    0 ≤ r → (∀ i, 0 ≤ u i) → u s ≤ finiteEnergy r L u s

/-- Both finite-horizon shift inequalities, including the exact boundary terms.
    For r=b⁻²>0 these are the inequalities in the manuscript, multiplied by r. -/
def EnergyShifts : Prop :=
  ∀ (r : ℝ) (L : ℕ) (u : ℤ → ℝ) (s : ℤ),
    0 ≤ r → r ≤ 1 → (∀ i, 0 ≤ u i) →
    (r * finiteEnergy r L u (s + 1) ≤
      finiteEnergy r L u s + r * (r ^ L * u (s + (L : ℤ) + 1))) ∧
    (r * finiteEnergy r L u (s - 1) ≤
      finiteEnergy r L u s + r * (r ^ L * u (s - (L : ℤ) - 1)))

end RP.Challenge
