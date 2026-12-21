module

public import Mathlib.Topology.Basic
public import Mathlib.Data.Fintype.Card

/-! # Covering dimension

A space has *covering dimension at most `n`* when every finite open cover can be shrunk to an open
cover in which any `n + 2` members with distinct indices have empty intersection (E. Čech 1933,
after H. Lebesgue 1911).

* `HasCoveringDimensionLE X n`.
-/

@[expose] public section

open Set

/-- `X` has covering dimension at most `n`: every finite open cover `U` of `X` has an open shrinking
`V` that covers `X` and in which any more than `n + 1` members have empty intersection. -/
def HasCoveringDimensionLE (X : Type*) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ (k : ℕ) (U : Fin k → Set X), (∀ i, IsOpen (U i)) → ⋃ i, U i = univ →
    ∃ V : Fin k → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ U i) ∧ ⋃ i, V i = univ ∧
      ∀ s : Finset (Fin k), n + 1 < s.card → ⋂ i ∈ s, V i = ∅
