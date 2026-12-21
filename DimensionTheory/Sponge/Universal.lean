module

public import DimensionTheory.Embedding.MengerSponge
public import DimensionTheory.Sponge.Dimension

/-! # The Menger sponge is universal

* `hasCoveringDimensionLE_one_iff_exists_isEmbedding_mengerCurve`: a compact metric space has
  covering dimension at most `1` if and only if it embeds in the Menger sponge.

One direction is Menger's theorem (`HasCoveringDimensionLE.exists_isEmbedding_mengerCurve`). The
other says that the sponge has dimension one (`smallInductiveDimension_mengerCurve`), since the
small inductive dimension passes to subspaces and bounds the covering dimension of a compact metric
space.
-/

@[expose] public section

open Topology

/-- **The Menger sponge is universal for the compact metric spaces of dimension at most one**: these
are, up to homeomorphism, its closed subspaces. -/
theorem hasCoveringDimensionLE_one_iff_exists_isEmbedding_mengerCurve {X : Type*} [MetricSpace X]
    [CompactSpace X] : HasCoveringDimensionLE X 1 ↔ ∃ f : X → mengerCurve, IsEmbedding f :=
  ⟨HasCoveringDimensionLE.exists_isEmbedding_mengerCurve, fun ⟨_, hf⟩ =>
    (hf.isInducing.hasSmallInductiveDimensionLT
      hasSmallInductiveDimensionLE_mengerCurve).hasCoveringDimensionLE⟩
