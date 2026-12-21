module

public import DimensionTheory.Covering.Inductive
public import DimensionTheory.Covering.Refinement
public import DimensionTheory.Euclidean.Lebesgue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Topology.InductiveDimension.Functions

/-! # The dimension of Euclidean space

* `smallInductiveDimension_euclideanSpace`: the small inductive dimension of `ℝⁿ` is `n`.
* `smallInductiveDimension_cube`: that of the cube `[0, 1]ⁿ` is `n`.
* `hasCoveringDimensionLE_cube_iff`: the cube `[0, 1]ⁿ` has covering dimension at most `m` if and
  only if `n ≤ m`.

The theorem on the small inductive dimension is due to K. Menger (1924) and P. Urysohn (1925,
announced in 1922), who reduce it to the Lebesgue covering theorem (R. Engelking, *Dimension
Theory*, notes to Section 1.8). The lower bound is this reduction, as in Menger (1929),
pp. 428-430: the covering dimension of the cube is at most its small inductive dimension.

The upper bound goes through spheres, an argument that was not taken from a source: a point of a
sphere has small neighborhoods in it whose frontiers lie on spheres of one dimension less, the
sections of the sphere by hyperplanes. Menger's neighborhoods are intervals, and he applies the sum
theorem to their faces.

## References

* K. Menger, *Zur Dimensions- und Kurventheorie*, Monatsh. Math. Phys. 36 (1929), 411-432.
* R. Engelking, *Dimension Theory*, North-Holland, 1978, Section 1.8.
-/

@[expose] public section

open Module Metric Set Topology TopologicalSpace

/-- The section of a sphere with center `0` by a small sphere centered at one of its points `p`
embeds in a sphere of the orthogonal complement of `p`. -/
theorem exists_isInducing_sphere_inter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (hrR : r < R) {p : E} (hp : p ∈ sphere (0 : E) R) :
    ∃ ρ > 0, ∃ f : (sphere (0 : E) R ∩ sphere p r : Set E) → sphere (0 : (ℝ ∙ p)ᗮ) ρ,
      IsInducing f := by
  rw [mem_sphere_zero_iff_norm] at hp
  set c : ℝ := R ^ 2 - r ^ 2 / 2 with hc
  have hR2 : 0 < R ^ 2 := by positivity
  have hr2 : 0 < r ^ 2 := by positivity
  have hrR2 : r ^ 2 < R ^ 2 := by gcongr
  have hinner : ∀ x ∈ sphere (0 : E) R ∩ sphere p r, inner ℝ x p = c := by
    rintro x ⟨hx, hxp⟩
    rw [mem_sphere_zero_iff_norm] at hx
    rw [mem_sphere, dist_eq_norm] at hxp
    have h := norm_sub_sq_real x p
    rw [hx, hxp, hp] at h
    linarith
  have hρ : 0 < R ^ 2 - c ^ 2 / R ^ 2 := by
    rw [sub_pos, div_lt_iff₀ hR2]
    nlinarith
  have horth : ∀ x : (sphere (0 : E) R ∩ sphere p r : Set E),
      (x : E) - (c / R ^ 2) • p ∈ (ℝ ∙ p)ᗮ := fun x => by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, hinner x x.property,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hp, div_mul_cancel₀ _ hR2.ne', sub_self]
  have hnorm : ∀ x : (sphere (0 : E) R ∩ sphere p r : Set E),
      (⟨_, horth x⟩ : (ℝ ∙ p)ᗮ) ∈ sphere (0 : (ℝ ∙ p)ᗮ) √(R ^ 2 - c ^ 2 / R ^ 2) := fun x => by
    have h : ‖(x : E) - (c / R ^ 2) • p‖ ^ 2 = R ^ 2 - c ^ 2 / R ^ 2 := by
      rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.1 x.property.1, real_inner_smul_right,
        hinner x x.property, norm_smul, mul_pow, hp, Real.norm_eq_abs, sq_abs]
      field_simp
      ring
    rw [mem_sphere_zero_iff_norm, ← h]
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  exact ⟨_, Real.sqrt_pos.2 hρ, fun x => ⟨_, hnorm x⟩, IsInducing.codRestrict
    (IsInducing.codRestrict ((Homeomorph.subRight _).isInducing.comp IsInducing.subtypeVal) horth)
    hnorm⟩

/-- A sphere of positive radius in a Euclidean space of dimension `m` has small inductive dimension
less than `m`. -/
theorem hasSmallInductiveDimensionLT_sphere (m : ℕ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hE : finrank ℝ E = m) {R : ℝ} (hR : 0 < R) :
    HasSmallInductiveDimensionLT (sphere (0 : E) R) m := by
  induction m generalizing E R with
  | zero =>
    have := finrank_zero_iff.1 hE
    refine hasSmallInductiveDimensionLT_zero_iff.2 ⟨fun ⟨x, hx⟩ => ?_⟩
    rw [Subsingleton.elim x 0, mem_sphere, dist_self] at hx
    exact hR.ne hx
  | succ m ih =>
    let b : Set (Set (sphere (0 : E) R)) :=
      {U | ∃ p : sphere (0 : E) R, ∃ r, 0 < r ∧ r < R ∧ U = ball p r}
    refine .succ m b (isTopologicalBasis_of_isOpen_of_nhds ?_ ?_) ?_
    · rintro _ ⟨p, r, -, -, rfl⟩
      exact isOpen_ball
    · intro p U hp hU
      obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU p hp
      have h1 : 0 < min ε (R / 2) := lt_min hε (half_pos hR)
      exact ⟨ball p (min ε (R / 2)), ⟨p, _, h1, (min_le_right _ _).trans_lt (half_lt_self hR), rfl⟩,
        mem_ball_self h1, (ball_subset_ball (min_le_left _ _)).trans hεU⟩
    · rintro _ ⟨p, r, hr, hrR, rfl⟩
      obtain ⟨ρ, hρ, f, hf⟩ := exists_isInducing_sphere_inter hR hr hrR p.property
      have hp0 : (p : E) ≠ 0 := ne_zero_of_mem_sphere hR.ne' p
      have hfin : finrank ℝ (ℝ ∙ (p : E))ᗮ = m := by
        have := Fact.mk hE
        exact Submodule.finrank_orthogonal_span_singleton hp0
      have hmaps : ∀ x : frontier (ball p r), ((x : sphere (0 : E) R) : E) ∈
          (sphere (0 : E) R ∩ sphere (p : E) r : Set E) := fun x =>
        ⟨x.val.property, (frontier_ball_subset_sphere x.property : dist x.val p = r)⟩
      refine IsInducing.hasSmallInductiveDimensionLT (hf.comp (g := f)
        (f := fun x : frontier (ball p r) => ⟨_, hmaps x⟩) ?_) (ih hfin hρ)
      exact IsInducing.codRestrict (IsInducing.subtypeVal.comp IsInducing.subtypeVal) hmaps

/-- The small inductive dimension of a Euclidean space is at most its linear dimension. -/
theorem hasSmallInductiveDimensionLE_of_finrank_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} (hE : finrank ℝ E = n) :
    HasSmallInductiveDimensionLE E n := by
  let b : Set (Set E) := {U | ∃ p : E, ∃ r, 0 < r ∧ U = ball p r}
  refine .succ n b (isTopologicalBasis_of_isOpen_of_nhds ?_ ?_) ?_
  · rintro _ ⟨p, r, -, rfl⟩
    exact isOpen_ball
  · intro p U hp hU
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU p hp
    exact ⟨ball p ε, ⟨p, ε, hε, rfl⟩, mem_ball_self hε, hεU⟩
  · rintro _ ⟨p, r, hr, rfl⟩
    have hmaps : ∀ x : frontier (ball p r), (x : E) - p ∈ sphere (0 : E) r := fun x => by
      rw [mem_sphere_zero_iff_norm, ← dist_eq_norm]
      exact frontier_ball_subset_sphere x.property
    refine IsInducing.hasSmallInductiveDimensionLT
      (f := fun x : frontier (ball p r) => (⟨_, hmaps x⟩ : sphere (0 : E) r)) ?_
      (hasSmallInductiveDimensionLT_sphere n hE hr)
    exact IsInducing.codRestrict
      ((Homeomorph.subRight p).isInducing.comp IsInducing.subtypeVal) hmaps

/-- The cube `[0, 1]ⁿ` as a subspace of `ℝⁿ`. -/
theorem isInducing_cube (n : ℕ) : IsInducing fun x : Fin n → unitInterval =>
    (WithLp.toLp 2 fun i => (x i : ℝ) : EuclideanSpace ℝ (Fin n)) :=
  (PiLp.homeomorph 2 fun _ : Fin n => ℝ).symm.isInducing.comp
    (IsInducing.piMap fun _ => IsInducing.subtypeVal)

/-- The small inductive dimension of the cube `[0, 1]ⁿ` is not less than `n`. -/
theorem not_hasSmallInductiveDimensionLT_cube (n : ℕ) :
    ¬ HasSmallInductiveDimensionLT (Fin n → unitInterval) n := by
  intro h
  cases n with
  | zero => exact (hasSmallInductiveDimensionLT_zero_iff.1 h).elim 0
  | succ n => exact not_hasCoveringDimensionLE_cube n h.hasCoveringDimensionLE

/-- The small inductive dimension of `ℝⁿ` is `n`. -/
theorem smallInductiveDimension_euclideanSpace (n : ℕ) :
    smallInductiveDimension (EuclideanSpace ℝ (Fin n)) = n :=
  smallInductiveDimension_eq n
    (hasSmallInductiveDimensionLE_of_finrank_eq finrank_euclideanSpace_fin) fun h =>
      not_hasSmallInductiveDimensionLT_cube n ((isInducing_cube n).hasSmallInductiveDimensionLT h)

/-- The small inductive dimension of the cube `[0, 1]ⁿ` is `n`. -/
theorem smallInductiveDimension_cube (n : ℕ) :
    smallInductiveDimension (Fin n → unitInterval) = n :=
  smallInductiveDimension_eq n ((isInducing_cube n).hasSmallInductiveDimensionLE
    (hasSmallInductiveDimensionLE_of_finrank_eq finrank_euclideanSpace_fin))
    (not_hasSmallInductiveDimensionLT_cube n)

/-- The cube `[0, 1]ⁿ` has covering dimension at most `m` if and only if `n ≤ m`. -/
theorem hasCoveringDimensionLE_cube_iff {n m : ℕ} :
    HasCoveringDimensionLE (Fin n → unitInterval) m ↔ n ≤ m := by
  refine ⟨fun h => ?_, fun h => HasCoveringDimensionLE.mono h ?_⟩
  · by_contra! hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hmn)
    exact not_hasCoveringDimensionLE_cube k (h.mono (Nat.lt_succ_iff.1 hmn))
  · exact HasSmallInductiveDimensionLT.hasCoveringDimensionLE ((isInducing_cube
      n).hasSmallInductiveDimensionLE (hasSmallInductiveDimensionLE_of_finrank_eq
        finrank_euclideanSpace_fin))
