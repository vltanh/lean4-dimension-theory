module

public import DimensionTheory.Covering.Defs
public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.MetricSpace.Basic

/-! # Covering dimension and small inductive dimension

* `HasCoveringDimensionLE.of_isClosed`: the covering dimension of a closed subspace is at most that
  of the space.
* `HasCoveringDimensionLE.of_iUnion_isClosed`: the finite sum theorem: a space that is the union of
  finitely many closed subspaces of covering dimension at most `n` has covering dimension at most `n`.
* `HasSmallInductiveDimensionLE.hasCoveringDimensionLE`: the covering dimension of a compact metric
  space is at most its small inductive dimension.
-/

@[expose] public section

open Set

theorem HasCoveringDimensionLE.of_isClosed {X : Type*} [TopologicalSpace X] {n : ℕ}
    (h : HasCoveringDimensionLE X n) {F : Set X} (hF : IsClosed F) :
    HasCoveringDimensionLE F n := by
  sorry

/-- The finite sum theorem for the covering dimension: shrink a given cover on one closed subspace
after the other. -/
theorem HasCoveringDimensionLE.of_iUnion_isClosed {X : Type*} [TopologicalSpace X] {n m : ℕ}
    {F : Fin m → Set X} (hF : ∀ i, IsClosed (F i)) (hcov : ⋃ i, F i = univ)
    (h : ∀ i, HasCoveringDimensionLE (F i) n) : HasCoveringDimensionLE X n := by
  sorry

/-- A compact metric space of small inductive dimension at most `n` has covering dimension at most
`n`. -/
theorem HasSmallInductiveDimensionLT.hasCoveringDimensionLE {X : Type*} [MetricSpace X]
    [CompactSpace X] {n : ℕ} (h : HasSmallInductiveDimensionLT X (n + 1)) :
    HasCoveringDimensionLE X n := by
  sorry
