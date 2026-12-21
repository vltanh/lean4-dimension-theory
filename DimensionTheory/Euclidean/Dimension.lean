module

public import DimensionTheory.Covering.Inductive
public import DimensionTheory.Euclidean.Lebesgue
public import Mathlib.Topology.InductiveDimension.Functions
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The dimension of Euclidean space

* `smallInductiveDimension_euclideanSpace`: the small inductive dimension of `ℝⁿ` is `n` (L. E. J.
  Brouwer 1913, P. Urysohn, K. Menger).
* `smallInductiveDimension_cube`: that of the cube `[0, 1]ⁿ` is `n`.
-/

@[expose] public section

/-- The small inductive dimension of `ℝⁿ` is `n`. -/
theorem smallInductiveDimension_euclideanSpace (n : ℕ) :
    smallInductiveDimension (EuclideanSpace ℝ (Fin n)) = n := by
  sorry

/-- The small inductive dimension of the cube `[0, 1]ⁿ` is `n`. -/
theorem smallInductiveDimension_cube (n : ℕ) :
    smallInductiveDimension (Fin n → unitInterval) = n := by
  sorry
