module

public import DimensionTheory.Embedding.HilbertCube
public import DimensionTheory.Embedding.NobelingSpace
public import DimensionTheory.Covering.Refinement
public import DimensionTheory.Sponge.Universal
public import DimensionTheory.ZeroDimensional.Cantor

/-!
# Solution: topological dimension and universal spaces

The statements of `palomar/TopologicalDimension/Challenge.lean`, word for word, proved from the
library.
-/

@[expose] public section

open Set

namespace TopologicalDimensionChallenge

open Topology TopologicalSpace

/-! ### The covering dimension -/

section CoveringDimension

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

theorem hasCoveringDimensionLE_iff_exists_refinement :
    HasCoveringDimensionLE X n ↔
      ∀ 𝒰 : Set (Set X), 𝒰.Finite → (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
        ∃ 𝒱 : Set (Set X), 𝒱.Finite ∧ (∀ V ∈ 𝒱, IsOpen V) ∧ (∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U) ∧
          ⋃₀ 𝒱 = univ ∧ ∀ 𝒲 ⊆ 𝒱, n + 1 < 𝒲.ncard → ⋂₀ 𝒲 = ∅ :=
  _root_.hasCoveringDimensionLE_iff_exists_refinement

theorem hasCoveringDimensionLE_of_iUnion_isClosed {m : ℕ} {F : Fin m → Set X}
    (hF : ∀ i, IsClosed (F i)) (hcov : ⋃ i, F i = univ)
    (h : ∀ i, HasCoveringDimensionLE (F i) n) : HasCoveringDimensionLE X n :=
  HasCoveringDimensionLE.of_iUnion_isClosed hF hcov h

end CoveringDimension

theorem hasCoveringDimensionLE_of_hasSmallInductiveDimensionLT {X : Type*} [MetricSpace X]
    [CompactSpace X] {n : ℕ} (h : HasSmallInductiveDimensionLT X (n + 1)) :
    HasCoveringDimensionLE X n :=
  h.hasCoveringDimensionLE

/-! ### The cube and Euclidean space -/

theorem exists_eq_zero_of_nonpos_of_nonneg {ι : Type*} [Finite ι]
    {f : (ι → unitInterval) → ι → ℝ} (hf : Continuous f) (h0 : ∀ x j, x j = 0 → f x j ≤ 0)
    (h1 : ∀ x j, x j = 1 → 0 ≤ f x j) : ∃ x, f x = 0 :=
  _root_.exists_eq_zero_of_nonpos_of_nonneg hf h0 h1

theorem hasCoveringDimensionLE_cube_iff {n m : ℕ} :
    HasCoveringDimensionLE (Fin n → unitInterval) m ↔ n ≤ m :=
  _root_.hasCoveringDimensionLE_cube_iff

theorem smallInductiveDimension_euclideanSpace (n : ℕ) :
    smallInductiveDimension (EuclideanSpace ℝ (Fin n)) = n :=
  _root_.smallInductiveDimension_euclideanSpace n

/-! ### Embeddings in Euclidean space -/

section Embedding

variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}

theorem dense_isEmbedding_forall_notMem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (h : HasCoveringDimensionLE X n) (hE : 2 * n + 1 ≤ Module.finrank ℝ E)
    (L : ℕ → AffineSubspace ℝ E) (hL : ∀ i, Module.finrank ℝ (L i).direction ≤ n) :
    Dense {f : C(X, E) | IsEmbedding f ∧ ∀ i x, f x ∉ L i} :=
  h.dense_isEmbedding_forall_notMem hE L hL

theorem exists_isEmbedding_ncard_rational_le (h : HasCoveringDimensionLE X n) :
    ∃ f : X → EuclideanSpace ℝ (Fin (2 * n + 1)), IsEmbedding f ∧
      ∀ x, {i | ∃ q : ℚ, f x i = q}.ncard ≤ n :=
  h.exists_isEmbedding_ncard_rational_le

end Embedding

/-! ### The Menger sponge -/

theorem mem_mengerCurve_iff_exists_digits {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ mengerCurve ↔ ∃ d : Fin 3 → ℕ → Fin 3, (∀ i, x i = Real.ofDigits (d i)) ∧
      ∀ n i j, i ≠ j → d i n = 1 → d j n ≠ 1 :=
  _root_.mem_mengerCurve_iff_exists_digits

theorem isCompact_mengerCurve : IsCompact mengerCurve :=
  _root_.isCompact_mengerCurve

theorem smallInductiveDimension_mengerCurve : smallInductiveDimension mengerCurve = 1 :=
  _root_.smallInductiveDimension_mengerCurve

theorem hasCoveringDimensionLE_one_iff_exists_isEmbedding_mengerCurve {X : Type*} [MetricSpace X]
    [CompactSpace X] : HasCoveringDimensionLE X 1 ↔ ∃ f : X → mengerCurve, IsEmbedding f :=
  _root_.hasCoveringDimensionLE_one_iff_exists_isEmbedding_mengerCurve

/-! ### The Cantor space and the Hilbert space -/

theorem exists_isEmbedding_nat_bool (X : Type*) [TopologicalSpace X] [T0Space X]
    [SecondCountableTopology X] [ZeroDimensionalSpace X] : ∃ f : X → ℕ → Bool, IsEmbedding f :=
  _root_.exists_isEmbedding_nat_bool X

theorem exists_isEmbedding_l2 (X : Type*) [MetricSpace X] [SeparableSpace X] :
    ∃ f : X → lp (fun _ : ℕ => ℝ) 2, IsEmbedding f :=
  _root_.exists_isEmbedding_l2 X

end TopologicalDimensionChallenge
