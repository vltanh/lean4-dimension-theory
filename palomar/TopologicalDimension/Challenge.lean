module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Topology.InductiveDimension.Functions
public import Mathlib.Topology.UnitInterval

/-!
# Challenge: topological dimension and universal spaces

The covering dimension and its relation to the small inductive dimension, the dimension of the cube
and of Euclidean space, and spaces that contain a copy of every space of a class: Euclidean space
and G. Nöbeling's space for the compact metric spaces of dimension at most `n`, K. Menger's
universal curve (the Menger sponge) for those of dimension at most `1`, the Cantor space for the
zero-dimensional separable metric spaces, and the Hilbert space `ℓ²` for all separable metric
spaces. Sources:

* [Č] E. Čech, *Příspěvek k teorii dimense*, Časopis Pěst. Mat. Fys. 62 (1933), 277–291;
* [M1] K. Menger, *Allgemeine Räume und Cartesische Räume*, Proc. Akad. Amsterdam 29 (1926), 476–482
  and 1125–1128;
* [M2] K. Menger, *Zur Dimensions- und Kurventheorie*, Monatsh. Math. Phys. 36 (1929), 411–432;
* [N] G. Nöbeling, *Über eine n-dimensionale Universalmenge im R_{2n+1}*, Math. Ann. 104 (1931),
  71–80;
* [U] P. Urysohn, *Der Hilbertsche Raum als Urbild der metrischen Räume*, Math. Ann. 92 (1924),
  302–304;
* [E] R. Engelking, *Dimension Theory*, North-Holland, 1978, for the history and for the proofs of
  the embedding theorems.

## Conventions

* `HasCoveringDimensionLE X n`: every finite open cover `U_1, …, U_k` of the topological space `X`
  has an open shrinking `V_i ⊆ U_i` that still covers `X` and in which any `n + 2` members with
  distinct indices have empty intersection. No separation axiom is assumed. The empty space
  satisfies it for every `n`; its dimension `-1` is not expressed.
  `hasCoveringDimensionLE_iff_exists_refinement` says that this is the definition by refinements.
* `smallInductiveDimension X` and `ZeroDimensionalSpace X` (a base of sets that are open and closed)
  are Mathlib's; the dimension of the empty space is `⊥`, and `HasSmallInductiveDimensionLT X (n+1)`
  says that the small inductive dimension is at most `n`.
* `unitInterval` is `[0, 1]`, and `Fin n → unitInterval` is the `n`-dimensional cube.
* `mengerCurve` is the set of the points of the unit cube of `ℝ³` of which, for every `n`, at most
  one coordinate lies in the open middle thirds `middleThirds n`, the intervals
  `((3k + 1) / 3^(n+1), (3k + 2) / 3^(n+1))`. `mem_mengerCurve_iff_exists_digits` describes it by
  ternary digits: this is what is left of the cube when it is divided into `27` cubes, those with
  two or three middle digits are removed, and this is repeated in each cube that is left.
* `lp (fun _ : ℕ => ℝ) 2` is the real Hilbert space `ℓ²`, and `Real.ofDigits d` is
  `∑ d_i / 3^(i+1)` for a sequence `d` of ternary digits.
* `IsEmbedding f`: `f` is a homeomorphism onto its image. For a compact space `X` the space
  `C(X, E)` has the topology of uniform convergence.

## Statements

* `hasCoveringDimensionLE_iff_exists_refinement` ([Č]; [E, Proposition 1.6.9], for normal spaces):
  the definitions of the covering dimension by shrinkings and by refinements agree.
* `hasCoveringDimensionLE_of_iUnion_isClosed`: the sum theorem for finitely many closed subspaces,
  in any topological space ([Č] proves it for countably many in a normal space).
* `hasCoveringDimensionLE_of_hasSmallInductiveDimensionLT` ([M2, pp. 428-430], in the proof of
  Theorem IV, for compact subsets of `ℝⁿ`): the covering dimension of a compact metric space is at
  most its small inductive dimension.
* `exists_eq_zero_of_nonpos_of_nonneg`: the Poincaré–Miranda theorem on the cube.
* `hasCoveringDimensionLE_cube_iff`, `smallInductiveDimension_euclideanSpace`: the `n`-dimensional
  cube has covering dimension `n`, a theorem that goes back to H. Lebesgue and L. E. J. Brouwer, and
  `ℝⁿ` has small inductive dimension `n`, a theorem of K. Menger and P. Urysohn.
* `dense_isEmbedding_forall_notMem` ([E, Theorem 1.11.4 and its proof], after W. Hurewicz): for a
  compact metric space `X` of covering dimension at most `n` and a real normed space `E` of
  dimension at least `2n + 1`, the embeddings of `X` in `E` whose image misses each of countably
  many given affine subspaces of dimension at most `n` are dense in `C(X, E)`.
* `exists_isEmbedding_ncard_rational_le` ([N]; [E, Theorem 1.11.5]): such a space embeds in
  `ℝ^(2n+1)` with image in the set of points with at most `n` rational coordinates. In particular it
  embeds in `ℝ^(2n+1)`, the theorem of Menger and Nöbeling.
* `mem_mengerCurve_iff_exists_digits`, `isCompact_mengerCurve`,
  `smallInductiveDimension_mengerCurve`: the Menger sponge in ternary digits, its compactness, and
  its dimension, which is one.
* `hasCoveringDimensionLE_one_iff_exists_isEmbedding_mengerCurve` ([M1]): a compact metric space has
  covering dimension at most `1` if and only if it embeds in the Menger sponge.
* `exists_isEmbedding_nat_bool` ([E, Theorem 1.3.15]): a zero-dimensional second countable `T₀`
  space embeds in the Cantor space.
* `exists_isEmbedding_l2` ([U]): a separable metric space embeds in `ℓ²`.

The definitions are copied word for word from `DimensionTheory/Defs.lean` (kept in sync by
`scripts/sync_challenge_defs.py`); the theorems are proved in
`palomar/TopologicalDimension/Solution.lean`.
-/

@[expose] public section

open Set

-- BEGIN SHARED DEFINITIONS: coveringDimension

/-- `X` has covering dimension at most `n`: every finite open cover `U` of `X` has an open shrinking
`V` that covers `X` and in which any more than `n + 1` members have empty intersection. -/
def HasCoveringDimensionLE (X : Type*) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ (k : ℕ) (U : Fin k → Set X), (∀ i, IsOpen (U i)) → ⋃ i, U i = univ →
    ∃ V : Fin k → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ U i) ∧ ⋃ i, V i = univ ∧
      ∀ s : Finset (Fin k), n + 1 < s.card → ⋂ i ∈ s, V i = ∅

-- END SHARED DEFINITIONS: coveringDimension

-- BEGIN SHARED DEFINITIONS: mengerCurve

/-- The open middle thirds of level `n`: the intervals `((3k+1)/3^(n+1), (3k+2)/3^(n+1))`,
`0 ≤ k < 3^n`. -/
noncomputable def middleThirds (n : ℕ) : Set ℝ :=
  ⋃ k : Fin (3 ^ n), Ioo ((3 * (k : ℕ) + 1 : ℝ) / 3 ^ (n + 1)) ((3 * (k : ℕ) + 2 : ℝ) / 3 ^ (n + 1))

/-- The Menger sponge: the points of the unit cube of `ℝ³` of which, at every level, at most one
coordinate lies in the open middle thirds of that level. -/
noncomputable def mengerCurve : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧
    ∀ n, ∀ i j, i ≠ j → x i ∈ middleThirds n → x j ∉ middleThirds n}

-- END SHARED DEFINITIONS: mengerCurve

namespace TopologicalDimensionChallenge

open Topology TopologicalSpace

/-! ### The covering dimension -/

section CoveringDimension

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

theorem hasCoveringDimensionLE_iff_exists_refinement :
    HasCoveringDimensionLE X n ↔
      ∀ 𝒰 : Set (Set X), 𝒰.Finite → (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
        ∃ 𝒱 : Set (Set X), 𝒱.Finite ∧ (∀ V ∈ 𝒱, IsOpen V) ∧ (∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U) ∧
          ⋃₀ 𝒱 = univ ∧ ∀ 𝒲 ⊆ 𝒱, n + 1 < 𝒲.ncard → ⋂₀ 𝒲 = ∅ := by
  sorry

theorem hasCoveringDimensionLE_of_iUnion_isClosed {m : ℕ} {F : Fin m → Set X}
    (hF : ∀ i, IsClosed (F i)) (hcov : ⋃ i, F i = univ)
    (h : ∀ i, HasCoveringDimensionLE (F i) n) : HasCoveringDimensionLE X n := by
  sorry

end CoveringDimension

theorem hasCoveringDimensionLE_of_hasSmallInductiveDimensionLT {X : Type*} [MetricSpace X]
    [CompactSpace X] {n : ℕ} (h : HasSmallInductiveDimensionLT X (n + 1)) :
    HasCoveringDimensionLE X n := by
  sorry

/-! ### The cube and Euclidean space -/

theorem exists_eq_zero_of_nonpos_of_nonneg {ι : Type*} [Finite ι]
    {f : (ι → unitInterval) → ι → ℝ} (hf : Continuous f) (h0 : ∀ x j, x j = 0 → f x j ≤ 0)
    (h1 : ∀ x j, x j = 1 → 0 ≤ f x j) : ∃ x, f x = 0 := by
  sorry

theorem hasCoveringDimensionLE_cube_iff {n m : ℕ} :
    HasCoveringDimensionLE (Fin n → unitInterval) m ↔ n ≤ m := by
  sorry

theorem smallInductiveDimension_euclideanSpace (n : ℕ) :
    smallInductiveDimension (EuclideanSpace ℝ (Fin n)) = n := by
  sorry

/-! ### Embeddings in Euclidean space -/

section Embedding

variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}

theorem dense_isEmbedding_forall_notMem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (h : HasCoveringDimensionLE X n) (hE : 2 * n + 1 ≤ Module.finrank ℝ E)
    (L : ℕ → AffineSubspace ℝ E) (hL : ∀ i, Module.finrank ℝ (L i).direction ≤ n) :
    Dense {f : C(X, E) | IsEmbedding f ∧ ∀ i x, f x ∉ L i} := by
  sorry

theorem exists_isEmbedding_ncard_rational_le (h : HasCoveringDimensionLE X n) :
    ∃ f : X → EuclideanSpace ℝ (Fin (2 * n + 1)), IsEmbedding f ∧
      ∀ x, {i | ∃ q : ℚ, f x i = q}.ncard ≤ n := by
  sorry

end Embedding

/-! ### The Menger sponge -/

theorem mem_mengerCurve_iff_exists_digits {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ mengerCurve ↔ ∃ d : Fin 3 → ℕ → Fin 3, (∀ i, x i = Real.ofDigits (d i)) ∧
      ∀ n i j, i ≠ j → d i n = 1 → d j n ≠ 1 := by
  sorry

theorem isCompact_mengerCurve : IsCompact mengerCurve := by
  sorry

theorem smallInductiveDimension_mengerCurve : smallInductiveDimension mengerCurve = 1 := by
  sorry

theorem hasCoveringDimensionLE_one_iff_exists_isEmbedding_mengerCurve {X : Type*} [MetricSpace X]
    [CompactSpace X] : HasCoveringDimensionLE X 1 ↔ ∃ f : X → mengerCurve, IsEmbedding f := by
  sorry

/-! ### The Cantor space and the Hilbert space -/

theorem exists_isEmbedding_nat_bool (X : Type*) [TopologicalSpace X] [T0Space X]
    [SecondCountableTopology X] [ZeroDimensionalSpace X] : ∃ f : X → ℕ → Bool, IsEmbedding f := by
  sorry

theorem exists_isEmbedding_l2 (X : Type*) [MetricSpace X] [SeparableSpace X] :
    ∃ f : X → lp (fun _ : ℕ => ℝ) 2, IsEmbedding f := by
  sorry

end TopologicalDimensionChallenge
