module

public import DimensionTheory.Covering.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Nöbeling's embedding theorem

G. Nöbeling, *Über eine n-dimensionale Universalmenge im R_{2n+1}*, Math. Ann. 104 (1931), 71-80,
after K. Menger (1926): a compact metric space of dimension at most `n` embeds in `ℝ^(2n+1)`, and the
embedding can avoid countably many given affine subspaces of dimension at most `n`. The proof by the
Baire category theorem is due to W. Hurewicz (1933): the maps of `X` into `ℝ^(2n+1)` that identify
only points at distance less than `ε`, and those that miss one subspace, form dense open sets.
-/

@[expose] public section

open Topology

/-- **Nöbeling's embedding theorem.** A compact metric space of covering dimension at most `n` has a
topological embedding into `ℝ^(2n+1)` whose image misses each of countably many given affine
subspaces of dimension at most `n`. -/
theorem HasCoveringDimensionLE.exists_isEmbedding_forall_notMem {X : Type*} [MetricSpace X]
    [CompactSpace X] {n : ℕ} (h : HasCoveringDimensionLE X n)
    (L : ℕ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin (2 * n + 1))))
    (hL : ∀ i, Module.finrank ℝ (L i).direction ≤ n) :
    ∃ f : X → EuclideanSpace ℝ (Fin (2 * n + 1)), IsEmbedding f ∧ ∀ i x, f x ∉ L i := by
  sorry
