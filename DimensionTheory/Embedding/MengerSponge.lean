module

public import DimensionTheory.Embedding.Nobeling
public import DimensionTheory.Embedding.TernaryInterpolation

/-! # Menger's universal curve

The Menger sponge `mengerCurve` is the set of points of the unit cube of `ℝ³` of which, at every
level `n`, at most one coordinate lies in the open middle thirds of level `n`, the intervals
`((3k + 1) / 3^(n+1), (3k + 2) / 3^(n+1))`.

* `HasCoveringDimensionLE.exists_isEmbedding_mengerCurve`: every compact metric space of covering
  dimension at most `1` embeds in the sponge.

The theorem is due to K. Menger (1926), who constructs systems of neighborhoods in the given space
and in the sponge that correspond to each other. The proof here goes through the embedding theorem
of G. Nöbeling (1931): the space embeds in `ℝ³` with an image that misses the lines
`{x | x i = r ∧ x j = s}`, `i ≠ j`, for rational `r` and `s`. An increasing function of one
variable, applied to the three coordinates, then carries the image into the sponge. This is the
route of Theorem 1.11.6 in R. Engelking's *Dimension Theory* (H. Bothe 1963), where the function is
a limit of piecewise linear ones. Here it is constructed in
`DimensionTheory.Embedding.TernaryInterpolation` from its values on a dense set.

## References

* K. Menger, *Allgemeine Räume und Cartesische Räume*, Proc. Akad. Amsterdam 29 (1926), 476-482 and
  1125-1128.
* G. Nöbeling, *Über eine n-dimensionale Universalmenge im R_{2n+1}*, Math. Ann. 104 (1931), 71-80.
* R. Engelking, *Dimension Theory*, North-Holland, 1978, Section 1.11.
-/

@[expose] public section

open Set Topology

/-- A compact metric space of covering dimension at most `1` embeds in `ℝ³` so that no point of the
image has two rational coordinates. -/
theorem HasCoveringDimensionLE.exists_isEmbedding_not_two_rational {X : Type*} [MetricSpace X]
    [CompactSpace X] (h : HasCoveringDimensionLE X 1) :
    ∃ f : X → EuclideanSpace ℝ (Fin 3), IsEmbedding f ∧
      ∀ x i j, i ≠ j → ∀ r s : ℚ, f x i = r → f x j ≠ s := by
  classical
  -- the lines parallel to a coordinate axis through the rational points
  let ℓ : (Fin 3 → ℚ) × Fin 3 → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) := fun q ↦
    AffineSubspace.mk' (WithLp.toLp 2 fun l ↦ (q.1 l : ℝ))
      (Submodule.span ℝ {EuclideanSpace.single q.2 (1 : ℝ)})
  have hℓ : ∀ q, Module.finrank ℝ (ℓ q).direction ≤ 1 := fun q ↦ by
    rw [AffineSubspace.direction_mk']
    exact (finrank_span_le_card _).trans (by simp)
  obtain ⟨u, hu⟩ := exists_surjective_nat ((Fin 3 → ℚ) × Fin 3)
  obtain ⟨f, hf, hfL⟩ := h.exists_isEmbedding_forall_notMem (n := 1) (fun i ↦ ℓ (u i))
    fun i ↦ hℓ (u i)
  refine ⟨f, hf, fun x i j hij r s hr hs ↦ ?_⟩
  obtain ⟨k, hki, hkj, hk⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ ∀ l, l ≠ i → l ≠ j → l = k := by
    clear * - hij
    decide +revert
  obtain ⟨m, hm⟩ := hu (fun l ↦ if l = i then r else if l = j then s else 0, k)
  refine hfL m x ?_
  rw [hm, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  refine ⟨f x k, ?_⟩
  ext l
  simp only [PiLp.smul_apply, vsub_eq_sub, PiLp.sub_apply, PiLp.single_apply, smul_eq_mul]
  by_cases hli : l = i
  · rw [ite_eq_right (hli ▸ hki.symm), ite_eq_left hli, hli, hr, mul_zero, sub_self]
  · by_cases hlj : l = j
    · rw [ite_eq_right (hlj ▸ hkj.symm), ite_eq_right hli, ite_eq_left hlj, hlj, hs, mul_zero,
        sub_self]
    · rw [ite_eq_left (hk l hli hlj), ite_eq_right hli, ite_eq_right hlj, hk l hli hlj, mul_one,
        Rat.cast_zero, sub_zero]

/-- If no point of a compact set in `ℝ³` has two rational coordinates, then for every finite set `F`
of rational numbers there is an `ε > 0` such that no point of the compact set has two coordinates at
distance less than `ε` from `F`. -/
theorem exists_pos_forall_not_two_near {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → EuclideanSpace ℝ (Fin 3)} (hf : Continuous f)
    (h : ∀ x i j, i ≠ j → ∀ r s : ℚ, f x i = r → f x j ≠ s) (F : Finset ℝ)
    (hF : (F : Set ℝ) ⊆ range ((↑) : ℚ → ℝ)) :
    ∃ ε > 0, ∀ i j, i ≠ j → ∀ r ∈ F, ∀ s ∈ F, ∀ x, |f x i - r| < ε → ¬ |f x j - s| < ε := by
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → ∀ r ∈ F, ∀ s ∈ F, ∀ x, |f x i - r| < ε →
      ¬ |f x j - s| < ε := by
    simp only [Filter.eventually_all, Filter.eventually_all_finset]
    intro i j hij r hr s hs
    obtain ⟨m, hm, hmx⟩ := (isCompact_univ (X := X)).exists_forall_le'
      (f := fun x ↦ max |f x i - r| |f x j - s|) (a := 0) (by fun_prop) fun x _ ↦ by
        obtain ⟨r', rfl⟩ := hF hr
        obtain ⟨s', rfl⟩ := hF hs
        by_cases hx : f x i = r'
        · exact lt_max_of_lt_right (abs_pos.2 (sub_ne_zero.2 (h x i j hij r' s' hx)))
        · exact lt_max_of_lt_left (abs_pos.2 (sub_ne_zero.2 hx))
    filter_upwards [Ioo_mem_nhdsGT hm] with ε hε x h₁ h₂
    exact ((hmx x (mem_univ x)).trans_lt (max_lt h₁ h₂)).not_gt hε.2
  obtain ⟨ε, hε, hpos⟩ := (key.and self_mem_nhdsWithin).exists
  exact ⟨ε, hpos, hε⟩

/-- **Menger's theorem on the universal curve** (1926). Every compact metric space of covering
dimension at most `1` has a topological embedding into the Menger sponge. -/
theorem HasCoveringDimensionLE.exists_isEmbedding_mengerCurve {X : Type*} [MetricSpace X]
    [CompactSpace X] (h : HasCoveringDimensionLE X 1) : ∃ f : X → mengerCurve, IsEmbedding f := by
  obtain ⟨f, hf, hfr⟩ := h.exists_isEmbedding_not_two_rational
  -- a number `ε F` for every finite set `F`
  have hex : ∀ F : Finset ℝ, ∃ ε > 0, (F : Set ℝ) ⊆ range ((↑) : ℚ → ℝ) → ∀ i j, i ≠ j →
      ∀ r ∈ F, ∀ s ∈ F, ∀ x, |f x i - r| < ε → ¬ |f x j - s| < ε := fun F ↦ by
    by_cases hF : (F : Set ℝ) ⊆ range ((↑) : ℚ → ℝ)
    · obtain ⟨ε, hε, hεF⟩ := exists_pos_forall_not_two_near hf.continuous hfr F hF
      exact ⟨ε, hε, fun _ ↦ hεF⟩
    · exact ⟨1, one_pos, fun hF' ↦ absurd hF' hF⟩
  choose ε hε hεF using hex
  -- a cube that contains the image
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hfC : ∀ x i, f x i ∈ Icc (-|C|) (|C| + 1) := fun x i ↦ by
    have h₁ := (PiLp.norm_apply_le (f x) i).trans ((hC x (mem_univ x)).trans (le_abs_self C))
    rw [Real.norm_eq_abs] at h₁
    exact ⟨neg_le_of_abs_le h₁, (le_of_abs_le h₁).trans (lt_add_one _).le⟩
  obtain ⟨g, hg, hgc, hg0, hg1, hgF⟩ := exists_strictMono_continuous_middleThirds
    (show -|C| < |C| + 1 by linarith [abs_nonneg C]) (Rat.denseRange_cast (𝕜 := ℝ)) hε
  have hmem : ∀ x, (WithLp.toLp 2 fun i ↦ g (f x i) : EuclideanSpace ℝ (Fin 3)) ∈ mengerCurve := by
    refine fun x ↦ ⟨fun i ↦ ⟨?_, ?_⟩, fun n i j hij hi hj ↦ ?_⟩
    · exact hg0 ▸ hg.monotone (hfC x i).1
    · exact hg1 ▸ hg.monotone (hfC x i).2
    · obtain ⟨F, hFD, hF⟩ := hgF n
      obtain ⟨r, hr, hri⟩ := hF _ hi
      obtain ⟨s, hs, hsj⟩ := hF _ hj
      exact hεF F hFD i j hij r hr s hs x hri hsj
  have hcont : Continuous fun x ↦ (⟨_, hmem x⟩ : mengerCurve) := by
    refine Continuous.subtype_mk ?_ _
    have := hf.continuous
    fun_prop
  refine ⟨_, (hcont.isClosedEmbedding fun x y hxy ↦ hf.injective ?_).isEmbedding⟩
  ext i
  exact hg.injective (congrFun (congrArg WithLp.ofLp (congrArg Subtype.val hxy)) i)
