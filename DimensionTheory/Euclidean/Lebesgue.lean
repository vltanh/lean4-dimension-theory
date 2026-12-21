module

public import DimensionTheory.Covering.Defs
public import Mathlib.Topology.UnitInterval

/-! # The Lebesgue covering theorem

* `not_hasCoveringDimensionLE_cube`: the cube `[0, 1]^(n+1)` does not have covering dimension at most
  `n` (H. Lebesgue 1911, L. E. J. Brouwer 1913), through the lemma of E. Sperner (1928) and the
  covering lemma of B. Knaster, C. Kuratowski and S. Mazurkiewicz (1929).
-/

@[expose] public section

/-- **The Lebesgue covering theorem.** The cube `[0, 1]^(n+1)` does not have covering dimension at
most `n`. -/
theorem not_hasCoveringDimensionLE_cube (n : ℕ) :
    ¬ HasCoveringDimensionLE (Fin (n + 1) → unitInterval) n := by
  sorry
