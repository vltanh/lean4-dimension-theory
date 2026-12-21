module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Points in general position

Finitely many points of a finite-dimensional real normed space can be moved by arbitrarily little so
that they are in general position with respect to each other and to a given affine subspace.

* `exists_dist_lt_forall_notMem`: countably many proper affine subspaces do not cover a ball.
* `AffineSubspace.sup_affineSpan_image_ne_top`: an affine subspace of dimension `d` and `m` points
  with `d + m < finrank ℝ E` do not span the space.
* `exists_generalPosition`: in a space of dimension at least `2n + 1`, given points can be moved by
  less than `δ` so that at most `2n + 2` of them are affinely independent and the affine span of at
  most `n + 1` of them misses a given affine subspace of dimension at most `n`. Both properties are
  stated in terms of the coefficients of affine combinations.
-/

@[expose] public section

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Countably many proper affine subspaces of a finite-dimensional space do not cover a ball: each
of them has Haar measure zero. -/
theorem exists_dist_lt_forall_notMem [FiniteDimensional ℝ E] {κ : Type*} [Countable κ]
    (S : κ → AffineSubspace ℝ E) (hS : ∀ k, S k ≠ ⊤) (c : E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q, dist q c < δ ∧ ∀ k, q ∉ S k := by
  borelize E
  by_contra! hcon
  let μ : MeasureTheory.Measure E := MeasureTheory.Measure.addHaar
  have hsub : Metric.ball c δ ⊆ ⋃ k, (S k : Set E) := fun q hq ↦ by
    obtain ⟨k, hk⟩ := hcon q hq
    exact Set.mem_iUnion.2 ⟨k, hk⟩
  have h0 : μ (⋃ k, (S k : Set E)) = 0 :=
    MeasureTheory.measure_iUnion_null fun k ↦
      MeasureTheory.Measure.addHaar_affineSubspace μ (S k) (hS k)
  exact (Metric.measure_ball_pos μ c hδ).ne' (MeasureTheory.measure_mono_null hsub h0)

/-- An affine combination of points of an affine subspace belongs to it. -/
theorem AffineSubspace.sum_smul_mem_of_sum_eq_one (S : AffineSubspace ℝ E) {ι : Type*}
    {s : Finset ι} {w : ι → ℝ} (hw : ∑ j ∈ s, w j = 1) {p : ι → E} (hp : ∀ j ∈ s, p j ∈ S) :
    ∑ j ∈ s, w j • p j ∈ S := by
  obtain ⟨j₀, hj₀⟩ : s.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    simp at hw
  have h : ∑ j ∈ s, w j • p j = (∑ j ∈ s, w j • (p j - p j₀)) +ᵥ p j₀ := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul, vadd_eq_add,
      sub_add_cancel]
  rw [h]
  exact S.vadd_mem_of_mem_direction
    (Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ _ (S.vsub_mem_direction (hp j hj) (hp _ hj₀)))
    (hp _ hj₀)

/-- A nonempty affine subspace of dimension `d` and `m` points with `d + m < finrank ℝ E` do not
span the space. -/
private theorem AffineSubspace.sup_affineSpan_image_ne_top_of_nonempty [FiniteDimensional ℝ E]
    (L : AffineSubspace ℝ E) {ι : Type*} [DecidableEq ι] (p : ι → E) (s : Finset ι)
    (h : finrank ℝ L.direction + s.card < finrank ℝ E) {l₀ : E} (hl₀ : l₀ ∈ L) :
    L ⊔ affineSpan ℝ (p '' s) ≠ ⊤ := by
  classical
  let V : Submodule ℝ E := L.direction ⊔ Submodule.span ℝ (s.image fun j ↦ p j - l₀ : Finset E)
  have hV : finrank ℝ V < finrank ℝ E := by
    refine lt_of_le_of_lt (Submodule.finrank_add_le_finrank_add_finrank _ _) ?_
    refine lt_of_le_of_lt (Nat.add_le_add_left ?_ _) h
    exact (finrank_span_finset_le_card _).trans Finset.card_image_le
  have hle : L ⊔ affineSpan ℝ (p '' s) ≤ AffineSubspace.mk' l₀ V := by
    refine sup_le (fun x hx ↦ ?_) (affineSpan_le.2 ?_)
    · rw [AffineSubspace.mem_mk']
      exact Submodule.mem_sup_left (L.vsub_mem_direction hx hl₀)
    · rintro _ ⟨j, hj, rfl⟩
      rw [SetLike.mem_coe, AffineSubspace.mem_mk']
      refine Submodule.mem_sup_right (Submodule.subset_span ?_)
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hj)
  intro htop
  rw [htop, top_le_iff] at hle
  have hd := congrArg AffineSubspace.direction hle
  rw [AffineSubspace.direction_mk', AffineSubspace.direction_top] at hd
  rw [hd, finrank_top] at hV
  exact hV.false

/-- At most `finrank ℝ E` points do not span the space. -/
theorem affineSpan_image_ne_top_of_card_le_finrank [FiniteDimensional ℝ E] {ι : Type*} (p : ι → E)
    (s : Finset ι) (h : s.card ≤ finrank ℝ E) : affineSpan ℝ (p '' s) ≠ ⊤ := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · have hle : affineSpan ℝ (p '' s) ≤ affineSpan ℝ {p a} ⊔ affineSpan ℝ (p '' (s.erase a)) := by
      rw [← AffineSubspace.span_union, ← Set.image_singleton, ← Set.image_union]
      refine affineSpan_mono ℝ (Set.image_mono fun j hj ↦ ?_)
      by_cases hja : j = a
      · exact Or.inl hja
      · exact Or.inr (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hja, hj⟩))
    refine ne_top_of_le_ne_top (AffineSubspace.sup_affineSpan_image_ne_top_of_nonempty
      (affineSpan ℝ {p a}) p _ ?_ (mem_affineSpan ℝ rfl)) hle
    rw [direction_affineSpan, vectorSpan_singleton, finrank_bot, zero_add]
    exact (Finset.card_erase_lt_of_mem ha).trans_le h

/-- An affine subspace of dimension `d` and `m` points with `d + m < finrank ℝ E` do not span the
space. -/
theorem AffineSubspace.sup_affineSpan_image_ne_top [FiniteDimensional ℝ E]
    (L : AffineSubspace ℝ E) {ι : Type*} (p : ι → E) (s : Finset ι)
    (h : finrank ℝ L.direction + s.card < finrank ℝ E) : L ⊔ affineSpan ℝ (p '' s) ≠ ⊤ := by
  classical
  rcases L.eq_bot_or_nonempty with rfl | ⟨l₀, hl₀⟩
  · rw [bot_sup_eq]
    exact affineSpan_image_ne_top_of_card_le_finrank p s (by lia)
  · exact sup_affineSpan_image_ne_top_of_nonempty L p s h hl₀

/-- Points in general position. In a space of dimension at least `2n + 1` the points `c j` can be
moved by less than `δ` to points `p j` such that

* at most `2n + 2` of them are affinely independent: an affine relation between them is trivial;
* no affine combination of at most `n + 1` of them lies in the affine subspace `L`, whose dimension
  is at most `n`.

The points are chosen one after the other, each outside the affine subspaces spanned by at most
`2n + 1` of the points before it, and outside those spanned by `L` and at most `n` of them. -/
theorem exists_generalPosition [FiniteDimensional ℝ E] {n : ℕ} (hE : 2 * n + 1 ≤ finrank ℝ E)
    (L : AffineSubspace ℝ E) (hL : finrank ℝ L.direction ≤ n) {ι : Type*} [Finite ι] (c : ι → E)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : ι → E, (∀ j, dist (p j) (c j) < δ) ∧
      (∀ s : Finset ι, s.card ≤ 2 * n + 2 → ∀ w : ι → ℝ, ∑ j ∈ s, w j = 0 →
        ∑ j ∈ s, w j • p j = 0 → ∀ j ∈ s, w j = 0) ∧
      ∀ s : Finset ι, s.card ≤ n + 1 → ∀ w : ι → ℝ, ∑ j ∈ s, w j = 1 →
        ∑ j ∈ s, w j • p j ∉ L := by
  classical
  have := Fintype.ofFinite ι
  suffices H : ∀ t : Finset ι, ∃ p : ι → E, (∀ j, dist (p j) (c j) < δ) ∧
      (∀ s ⊆ t, s.card ≤ 2 * n + 2 → ∀ w : ι → ℝ, ∑ j ∈ s, w j = 0 →
        ∑ j ∈ s, w j • p j = 0 → ∀ j ∈ s, w j = 0) ∧
      ∀ s ⊆ t, s.card ≤ n + 1 → ∀ w : ι → ℝ, ∑ j ∈ s, w j = 1 → ∑ j ∈ s, w j • p j ∉ L by
    obtain ⟨p, h₁, h₂, h₃⟩ := H Finset.univ
    exact ⟨p, h₁, fun s ↦ h₂ s s.subset_univ, fun s ↦ h₃ s s.subset_univ⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨c, fun j ↦ by rwa [dist_self], fun s hs _ w _ _ j hj ↦ ?_, fun s hs _ w hw ↦ ?_⟩
    · exact absurd (hs hj) (Finset.notMem_empty j)
    · rw [Finset.subset_empty.1 hs, Finset.sum_empty] at hw
      exact absurd hw zero_ne_one
  | insert a t hat ih =>
    obtain ⟨p, hp, h₁, h₂⟩ := ih
    -- the new point avoids finitely many proper affine subspaces
    let κ := {s : Finset ι // s.card ≤ 2 * n + 1} ⊕ {s : Finset ι // s.card ≤ n}
    let S : κ → AffineSubspace ℝ E := Sum.elim (fun s ↦ affineSpan ℝ (p '' s.1))
      fun s ↦ L ⊔ affineSpan ℝ (p '' s.1)
    have hS : ∀ k, S k ≠ ⊤ := by
      rintro (⟨s, hs⟩ | ⟨s, hs⟩)
      · exact affineSpan_image_ne_top_of_card_le_finrank p s (hs.trans hE)
      · exact L.sup_affineSpan_image_ne_top p s (by lia)
    obtain ⟨q, hq, hqS⟩ := exists_dist_lt_forall_notMem S hS (c a) hδ
    have hq₁ : ∀ s : Finset ι, s.card ≤ 2 * n + 1 → q ∉ affineSpan ℝ (p '' s) :=
      fun s hs ↦ hqS (Sum.inl ⟨s, hs⟩)
    have hq₂ : ∀ s : Finset ι, s.card ≤ n → q ∉ L ⊔ affineSpan ℝ (p '' s) :=
      fun s hs ↦ hqS (Sum.inr ⟨s, hs⟩)
    -- sums with the new family of points
    have hsum : ∀ s : Finset ι, a ∉ s → ∀ w : ι → ℝ,
        ∑ j ∈ s, w j • Function.update p a q j = ∑ j ∈ s, w j • p j := fun s has w ↦
      Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj has)]
    have hsum' : ∀ s : Finset ι, a ∈ s → ∀ w : ι → ℝ,
        ∑ j ∈ s, w j • Function.update p a q j = w a • q + ∑ j ∈ s.erase a, w j • p j :=
      fun s has w ↦ by
        rw [← Finset.add_sum_erase s _ has, hsum _ (Finset.notMem_erase a s),
          Function.update_self]
    have hsub : ∀ s ⊆ insert a t, s.erase a ⊆ t := fun s hs ↦ Finset.subset_insert_iff.1 hs
    have hsub' : ∀ s ⊆ insert a t, a ∉ s → s ⊆ t := fun s hs has ↦
      (Finset.subset_insert_iff_of_notMem has).1 hs
    refine ⟨Function.update p a q, fun j ↦ ?_, fun s hs hcard w hw hwp ↦ ?_,
      fun s hs hcard w hw hwp ↦ ?_⟩
    · by_cases hj : j = a
      · rw [hj, Function.update_self]
        exact hq
      · rw [Function.update_of_ne hj]
        exact hp j
    · by_cases has : a ∈ s
      · have hcard' : (s.erase a).card ≤ 2 * n + 1 := by
          rw [Finset.card_erase_of_mem has]
          lia
        rw [hsum' s has] at hwp
        rw [← Finset.add_sum_erase s _ has] at hw
        have hwa : w a = 0 := by
          by_contra hwa
          refine hq₁ (s.erase a) hcard' ?_
          have hq' : q = ∑ j ∈ s.erase a, (-(w a)⁻¹ * w j) • p j := by
            simp only [mul_smul, ← Finset.smul_sum]
            rw [neg_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_left hwp, inv_smul_smul₀ hwa]
          rw [hq']
          refine AffineSubspace.sum_smul_mem_of_sum_eq_one _ ?_ fun j hj ↦
            mem_affineSpan ℝ (Set.mem_image_of_mem p hj)
          rw [← Finset.mul_sum, eq_neg_of_add_eq_zero_right hw, neg_mul_neg, inv_mul_cancel₀ hwa]
        rw [hwa, zero_smul, zero_add] at hwp
        rw [hwa, zero_add] at hw
        intro j hj
        by_cases hja : j = a
        · rw [hja, hwa]
        · exact h₁ _ (hsub s hs) (by lia) w hw hwp j (Finset.mem_erase.2 ⟨hja, hj⟩)
      · rw [hsum s has] at hwp
        exact h₁ s (hsub' s hs has) hcard w hw hwp
    · by_cases has : a ∈ s
      · have hcard' : (s.erase a).card ≤ n := by
          rw [Finset.card_erase_of_mem has]
          lia
        rw [hsum' s has] at hwp
        rw [← Finset.add_sum_erase s _ has] at hw
        by_cases hwa : w a = 0
        · rw [hwa, zero_smul, zero_add] at hwp
          rw [hwa, zero_add] at hw
          exact h₂ _ (hsub s hs) (by lia) w hw hwp
        · refine hq₂ (s.erase a) hcard' ?_
          have hyS := (le_sup_left : L ≤ L ⊔ affineSpan ℝ (p '' (s.erase a))) hwp
          set y := w a • q + ∑ j ∈ s.erase a, w j • p j with hy
          have hqy : q = (w a)⁻¹ • ∑ j ∈ s.erase a, w j • (y - p j) +ᵥ y := by
            have h' : ∑ j ∈ s.erase a, w j • (y - p j) = w a • (q - y) := by
              simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
              rw [eq_sub_of_add_eq' hw, sub_smul, one_smul]
              nth_rw 1 [hy]
              abel
            rw [h', inv_smul_smul₀ hwa, vadd_eq_add, sub_add_cancel]
          rw [hqy]
          refine AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ _
            (Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
              (AffineSubspace.vsub_mem_direction hyS ?_))) hyS
          exact (le_sup_right : _ ≤ L ⊔ affineSpan ℝ (p '' (s.erase a)))
            (mem_affineSpan ℝ (Set.mem_image_of_mem p hj))
      · rw [hsum s has] at hwp
        exact h₂ s (hsub' s hs has) hcard w hw hwp
