module

public import DimensionTheory.Covering.Inductive
public import DimensionTheory.Euclidean.PoincareMiranda
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The Lebesgue covering theorem

* `not_hasCoveringDimensionLE_cube`: the cube `[0, 1]^(n+1)` does not have covering dimension at
  most `n`.

H. Lebesgue stated the theorem in 1911 with a proof that has a gap. L. E. J. Brouwer (1913) and
Lebesgue (1921) proved it, and W. Hurewicz (1929) simplified the proof. Brouwer uses the degree of a
map, Lebesgue and Hurewicz decompositions of the cube into intervals.

The proof here is another one, not taken from a source, and goes through the Poincaré–Miranda
theorem. Cover the cube by open sets none of which meets two opposite faces, attach to each of them
a vertex of the cube that lies on the faces it meets, and map the cube to itself by a partition of
unity with these vertices as values. The map sends every face into itself, so by the
Poincaré–Miranda theorem it takes every value in the open cube. If at most `n + 1` members of the
cover had a common point, every value of the map would lie in an affine subspace spanned by `n + 1`
vertices, and finitely many such subspaces do not cover the open cube.

## References

* H. Lebesgue, *Sur la non-applicabilité de deux domaines appartenant respectivement à des espaces à
  n et n + p dimensions*, Math. Ann. 70 (1911), 166-168.
* L. E. J. Brouwer, *Über den natürlichen Dimensionsbegriff*, J. reine angew. Math. 142 (1913),
  146-152.
* H. Lebesgue, *Sur les correspondances entre les points de deux espaces*, Fund. Math. 2 (1921),
  256-285.
* W. Hurewicz, *Über ein topologisches Theorem*, Math. Ann. 101 (1929), 210-218.
-/

@[expose] public section

open Set MeasureTheory

/-- Given finitely many points of `ℝ^ι`, some point of the open unit cube lies in no affine subspace
spanned by at most `card ι` of them. -/
theorem exists_notMem_affineSpan {ι κ : Type*} [Fintype ι] [Finite κ] (p : κ → ι → ℝ) :
    ∃ y : ι → ℝ, (∀ j, 0 < y j ∧ y j < 1) ∧
      ∀ t : Finset κ, t.card ≤ Fintype.card ι → y ∉ affineSpan ℝ (p '' t) := by
  classical
  have hspan : ∀ t : Finset κ, t.card ≤ Fintype.card ι → affineSpan ℝ (p '' t) ≠ ⊤ := by
    intro t ht htop
    rcases Nat.eq_zero_or_pos t.card with h0 | hpos
    · rw [Finset.card_eq_zero.1 h0, Finset.coe_empty, image_empty,
        AffineSubspace.span_empty] at htop
      exact AffineSubspace.bot_ne_top ℝ _ _ htop
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have h1 := finrank_vectorSpan_image_finset_le ℝ p t hm
      rw [← direction_affineSpan, Finset.coe_image, htop,
        AffineSubspace.direction_top, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
      omega
  have hnull : volume (⋃ t : {t : Finset κ // t.card ≤ Fintype.card ι},
      (affineSpan ℝ (p '' t.val) : Set (ι → ℝ))) = 0 := by
    exact measure_iUnion_null fun t => Measure.addHaar_affineSubspace _ _ (hspan t.val t.property)
  have hcube : volume (Set.pi univ fun _ : ι => Ioo (0 : ℝ) 1) = 1 := by
    simp [Real.volume_pi_Ioo]
  by_contra! hc
  refine one_ne_zero (hcube.symm.trans (measure_mono_null (fun y hy => ?_) hnull))
  obtain ⟨t, ht, hyt⟩ := hc y fun j => hy j (mem_univ j)
  exact mem_iUnion.2 ⟨⟨t, ht⟩, hyt⟩

/-- **The Lebesgue covering theorem.** The cube `[0, 1]^(n+1)` does not have covering dimension at
most `n`. -/
theorem not_hasCoveringDimensionLE_cube (n : ℕ) :
    ¬ HasCoveringDimensionLE (Fin (n + 1) → unitInterval) n := by
  classical
  intro h
  -- the cover, whose member `ε` misses one of each two opposite faces
  let U : (Fin (n + 1) → Bool) → Set (Fin (n + 1) → unitInterval) :=
    fun ε => ⋂ j, {x | x j ≠ if ε j then 0 else 1}
  have hU : ∀ ε, IsOpen (U ε) := fun ε =>
    isOpen_iInter_of_finite fun j => isOpen_ne_fun (continuous_apply j) continuous_const
  have hUc : ⋃ ε, U ε = univ := eq_univ_of_forall fun x => by
    refine mem_iUnion.2 ⟨fun j => decide (x j ≠ 0), mem_iInter.2 fun j => ?_⟩
    by_cases hj : x j = 0 <;> simp [hj]
  obtain ⟨V, hVo, hVU, hVc, hV⟩ := h.exists_shrinking hU hUc
  -- the vertices and the value to be missed
  let p : (Fin (n + 1) → Bool) → Fin (n + 1) → ℝ := fun ε j => if ε j then 1 else 0
  obtain ⟨y, hy01, hy⟩ := exists_notMem_affineSpan p
  -- the partition of unity, up to normalization
  let φ : (Fin (n + 1) → Bool) → (Fin (n + 1) → unitInterval) → ℝ :=
    fun ε x => Metric.infDist x (V ε)ᶜ
  have hφ0 : ∀ ε x, 0 ≤ φ ε x := fun ε x => Metric.infDist_nonneg
  have hφpos : ∀ ε x, x ∈ V ε → 0 < φ ε x := fun ε x hx => by
    refine ((hVo ε).isClosed_compl.notMem_iff_infDist_pos ?_).1 (fun h' => h' hx)
    refine ⟨fun j => if ε j then 0 else 1, fun h' => ?_⟩
    exact mem_iInter.1 (hVU ε h') 0 rfl
  have hφzero : ∀ ε x, x ∉ V ε → φ ε x = 0 := fun ε x hx => Metric.infDist_zero_of_mem hx
  have hf0 : ∀ x j, x j = 0 → ∑ ε, φ ε x * (p ε j - y j) ≤ 0 := fun x j hj => by
    refine Finset.sum_nonpos fun ε _ => ?_
    by_cases hε : x ∈ V ε
    · have : ε j = false := by
        by_contra h'
        rw [Bool.not_eq_false] at h'
        exact mem_iInter.1 (hVU ε hε) j (by simp [h', hj])
      refine mul_nonpos_of_nonneg_of_nonpos (hφ0 ε x) ?_
      simp only [p, this, Bool.false_eq_true, ite_false]
      linarith [(hy01 j).1]
    · rw [hφzero ε x hε, zero_mul]
  have hf1 : ∀ x j, x j = 1 → 0 ≤ ∑ ε, φ ε x * (p ε j - y j) := fun x j hj => by
    refine Finset.sum_nonneg fun ε _ => ?_
    by_cases hε : x ∈ V ε
    · have : ε j = true := by
        by_contra h'
        rw [Bool.not_eq_true] at h'
        exact mem_iInter.1 (hVU ε hε) j (by simp [h', hj])
      refine mul_nonneg (hφ0 ε x) ?_
      simp only [p, this, ite_true]
      linarith [(hy01 j).2]
    · rw [hφzero ε x hε, zero_mul]
  obtain ⟨x, hx⟩ := exists_eq_zero_of_nonpos_of_nonneg
    (f := fun x j => ∑ ε, φ ε x * (p ε j - y j))
    (continuous_pi fun j => continuous_finsetSum _ fun ε _ =>
      (Metric.continuous_infDist_pt _).mul continuous_const) hf0 hf1
  -- the members of the cover that contain the zero
  let t : Finset (Fin (n + 1) → Bool) := {ε | x ∈ V ε}
  have ht : t.card ≤ n + 1 := by
    by_contra hc
    refine eq_empty_iff_forall_notMem.1 (hV t (not_le.1 hc)) x (mem_iInter₂.2 fun ε hε => ?_)
    exact (Finset.mem_filter.1 hε).2
  have hsum : 0 < ∑ ε ∈ t, φ ε x := by
    obtain ⟨ε, hε⟩ := mem_iUnion.1 (hVc.ge (mem_univ x))
    exact Finset.sum_pos (fun ε hε => hφpos ε x (Finset.mem_filter.1 hε).2)
      ⟨ε, Finset.mem_filter.2 ⟨Finset.mem_univ _, hε⟩⟩
  refine hy t (by simpa using ht) (convexHull_subset_affineSpan _ ?_)
  have hy' : t.centerMass (fun ε => φ ε x) p = y := by
    rw [Finset.centerMass, inv_smul_eq_iff₀ hsum.ne']
    funext j
    have h1 : ∑ ε ∈ t, φ ε x * (p ε j - y j) = 0 := by
      refine (Finset.sum_subset (Finset.subset_univ t) fun ε _ hε => ?_).trans (congrFun hx j)
      rw [hφzero ε x fun h' => hε (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩), zero_mul]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at h1
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using sub_eq_zero.1 h1
  rw [← hy']
  exact Finset.centerMass_mem_convexHull t (fun ε _ => hφ0 ε x) hsum
    fun ε hε => mem_image_of_mem p hε
