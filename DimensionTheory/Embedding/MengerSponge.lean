module

public import DimensionTheory.Embedding.Nobeling

/-! # Menger's universal curve

The Menger sponge is the set of points of the unit cube of `ℝ³` of which, at every level `n`, at most
one coordinate lies in the open middle thirds of level `n`, the intervals
`((3k + 1) / 3^(n+1), (3k + 2) / 3^(n+1))`.

* `middleThirds n`, `mengerCurve`.
* `HasCoveringDimensionLE.exists_isEmbedding_mengerCurve`: every compact metric space of covering
  dimension at most `1` embeds in the sponge (K. Menger 1926).
-/

@[expose] public section

open Set Topology

/-- The open middle thirds of level `n`: the intervals `((3k+1)/3^(n+1), (3k+2)/3^(n+1))`,
`0 ≤ k < 3^n`. -/
noncomputable def middleThirds (n : ℕ) : Set ℝ :=
  ⋃ k : Fin (3 ^ n), Ioo ((3 * (k : ℕ) + 1 : ℝ) / 3 ^ (n + 1)) ((3 * (k : ℕ) + 2 : ℝ) / 3 ^ (n + 1))

/-- The Menger sponge: the points of the unit cube of `ℝ³` of which, at every level, at most one
coordinate lies in the open middle thirds of that level. -/
noncomputable def mengerCurve : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧
    ∀ n, ∀ i j, i ≠ j → x i ∈ middleThirds n → x j ∉ middleThirds n}

/-- **Menger's theorem on the universal curve** (1926). Every compact metric space of covering
dimension at most `1` has a topological embedding into the Menger sponge. -/
theorem HasCoveringDimensionLE.exists_isEmbedding_mengerCurve {X : Type*} [MetricSpace X]
    [CompactSpace X] (h : HasCoveringDimensionLE X 1) : ∃ f : X → mengerCurve, IsEmbedding f := by
  sorry
