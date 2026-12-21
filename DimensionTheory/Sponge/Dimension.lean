module

public import DimensionTheory.Euclidean.Dimension
public import DimensionTheory.Sponge.Digits
public import DimensionTheory.ZeroDimensional.Basic

/-! # The Menger sponge is compact and has dimension one

* `isCompact_mengerCurve`: the sponge is compact.
* `smallInductiveDimension_mengerCurve`: its small inductive dimension is `1`.
* `hasCoveringDimensionLE_mengerCurve`: it has covering dimension at most `1`.

The sponge contains a segment, so its dimension is not less than `1`. For the upper bound it is cut
by the planes through the centers `(2k + 1) / (2 · 3^N)` of the middle thirds of a level `N`: the
boxes with faces in these planes, for all `N`, form a base, and the points of the sponge on these
planes, for one `N`, form a zero-dimensional set (`zeroDimensionalSpace_mengerCurve_center`). Indeed
a center of level `N` lies in the open middle thirds of every level `n ≥ N`. If one coordinate of a
point of the sponge is a center of level `N`, the other two therefore avoid the open middle thirds
of all these levels, and the numbers of `[0, 1]` with this property have a dense complement. This
argument was not taken from a source. R. Engelking, *Dimension Theory*, Section 1.11, obtains the
upper bound from maps of the sponge with small fibers into the edges of cubes.
-/

@[expose] public section

open Set Topology

/-- The open middle thirds of level `n` form an open set. -/
theorem isOpen_middleThirds (n : ℕ) : IsOpen (middleThirds n) :=
  isOpen_iUnion fun _ => isOpen_Ioo

/-- A number of `[0, 1]` that is close to the center of a middle third of level `N` lies in the open
middle thirds of level `N`. -/
theorem mem_middleThirds_of_abs_sub_lt {N : ℕ} {c t : ℝ} {k : ℤ} (hc : 2 * 3 ^ N * c = 2 * k + 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (h : |t - c| < 1 / (2 * 3 ^ (N + 1))) : t ∈ middleThirds N := by
  have h3 : (0 : ℝ) < 3 ^ N := by positivity
  rw [lt_div_iff₀ (by positivity), pow_succ] at h
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (show |2 * (3 ^ N * 3) * (t - c)| < 1 by
    rwa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (3 ^ N * 3)), mul_comm])
  refine (mem_middleThirds_iff ht).2 ⟨k, ?_⟩
  rw [pow_succ]
  constructor <;> linarith

/-- The center of a middle third of level `N` lies in the open middle thirds of every level
`n ≥ N`. -/
theorem mem_middleThirds_of_center {N n : ℕ} (hNn : N ≤ n) {c : ℝ} {k : ℤ}
    (hc : 2 * 3 ^ N * c = 2 * k + 1) (hc01 : c ∈ Icc (0 : ℝ) 1) : c ∈ middleThirds n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hNn
  obtain ⟨p, hp⟩ : Odd ((3 : ℤ) ^ m * (2 * k + 1)) :=
    (Odd.pow (by decide)).mul (odd_two_mul_add_one k)
  refine mem_middleThirds_of_abs_sub_lt (k := p) ?_ hc01 (by rw [sub_self, abs_zero]; positivity)
  have : (3 : ℝ) ^ m * (2 * k + 1) = 2 * p + 1 := by exact_mod_cast hp
  rw [← this, ← hc]
  ring

/-- Between two different real numbers there are centers of middle thirds of arbitrarily high
level. -/
theorem exists_center_between (N : ℕ) {u v : ℝ} (huv : u < v) :
    ∃ n ≥ N, ∃ c, ∃ k : ℤ, 2 * 3 ^ n * c = 2 * (k : ℝ) + 1 ∧ u < c ∧ c < v := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (sub_pos.2 huv) (by norm_num : (1 / 3 : ℝ) < 1)
  have hn : (1 / 3 : ℝ) ^ max m N < v - u :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left m N)).trans_lt hm
  refine ⟨max m N, le_max_right m N, ?_⟩
  generalize max m N = n at hn
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  rw [one_div_pow, div_lt_iff₀ h3] at hn
  have h₁ := Int.floor_le (3 ^ n * u - 1 / 2)
  have h₂ := Int.lt_floor_add_one (3 ^ n * u - 1 / 2)
  refine ⟨(2 * (⌊3 ^ n * u - 1 / 2⌋ + 1 : ℤ) + 1) / (2 * 3 ^ n), ⌊3 ^ n * u - 1 / 2⌋ + 1,
    mul_div_cancel₀ _ (by positivity), ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    push_cast
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    push_cast
    linarith

/-- The numbers of `[0, 1]` that avoid the open middle thirds of all levels `n ≥ N` have a dense
complement. -/
theorem dense_compl_setOf_forall_notMem_middleThirds (N : ℕ) :
    Dense {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ ∀ n ≥ N, t ∉ middleThirds n}ᶜ :=
  dense_of_exists_between fun _ _ huv =>
    let ⟨n, hn, c, _, hc, huc, hcv⟩ := exists_center_between N huv
    ⟨c, fun h => h.2 n hn (mem_middleThirds_of_center le_rfl hc h.1), huc, hcv⟩

/-- A neighborhood of a point of `ℝ³` contains a cube around the point. -/
theorem EuclideanSpace.exists_forall_abs_sub_lt {ι : Type*} [Finite ι] {x : EuclideanSpace ℝ ι}
    {U : Set (EuclideanSpace ℝ ι)} (hU : U ∈ 𝓝 x) :
    ∃ ε > 0, ∀ y : EuclideanSpace ℝ ι, (∀ i, |y i - x i| < ε) → y ∈ U := by
  cases nonempty_fintype ι
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1
    ((PiLp.continuous_toLp 2 fun _ : ι => ℝ).continuousAt.preimage_mem_nhds
      (x := WithLp.ofLp x) hU)
  exact ⟨ε, hε, fun y hy => h ((dist_pi_lt_iff hε).2 hy)⟩

/-- If one coordinate of a point of the sponge is the center of a middle third of level `N`, then
the others avoid the open middle thirds of all levels `n ≥ N`. -/
theorem notMem_middleThirds_of_center {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ mengerCurve) {N : ℕ}
    {i j : Fin 3} (hij : i ≠ j) {k : ℤ} (hk : 2 * 3 ^ N * x i = 2 * k + 1) :
    ∀ n ≥ N, x j ∉ middleThirds n := fun n hn =>
  hx.2 n i j hij (mem_middleThirds_of_center hn hk (hx.1 i))

/-- The points of the Menger sponge of which a coordinate is the center of a middle third of level
`N` form a zero-dimensional set. -/
theorem zeroDimensionalSpace_mengerCurve_center (N : ℕ) :
    ZeroDimensionalSpace {x : EuclideanSpace ℝ (Fin 3) |
      x ∈ mengerCurve ∧ ∃ i, ∃ k : ℤ, 2 * 3 ^ N * x i = 2 * (k : ℝ) + 1} := by
  refine zeroDimensionalSpace_of_forall_exists_frontier_disjoint ?_
  rintro x ⟨hx, i₀, k₀, hk₀⟩ U hU
  have h3 : (0 : ℝ) < 3 ^ N := by positivity
  obtain ⟨ε, hε, hεU⟩ := EuclideanSpace.exists_forall_abs_sub_lt hU
  -- a small box whose faces, except two, have coordinates outside the set of the previous lemmas
  let δ : ℝ := min ε (1 / (2 * 3 ^ (N + 1)))
  have hδ : 0 < δ := lt_min hε (by positivity)
  have hD := dense_compl_setOf_forall_notMem_middleThirds N
  choose a ha haδ hax using fun i => hD.exists_between (sub_lt_self (x i) hδ)
  choose b hb hxb hbδ using fun i => hD.exists_between (lt_add_of_pos_right (x i) hδ)
  have hbox : ∀ y : EuclideanSpace ℝ (Fin 3), (∀ i, y i ∈ Icc (a i) (b i)) →
      ∀ i, |y i - x i| < δ := fun y hy i =>
    abs_lt.2 ⟨by linarith [(hy i).1, haδ i], by linarith [(hy i).2, hbδ i]⟩
  have hc : ∀ i, Continuous fun y : EuclideanSpace ℝ (Fin 3) => y i := fun i => by fun_prop
  have hVo : IsOpen {y : EuclideanSpace ℝ (Fin 3) | ∀ i, y i ∈ Ioo (a i) (b i)} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (hc i)
  refine ⟨_, hVo, fun i => ⟨hax i, hxb i⟩, fun y hy => hεU y fun i =>
    (hbox y (fun i => Ioo_subset_Icc_self (hy i)) i).trans_le (min_le_left _ _), ?_⟩
  rw [hVo.frontier_eq, disjoint_left]
  rintro y ⟨hyc, hyV⟩ ⟨hy, i, k, hk⟩
  have hyI : ∀ i, y i ∈ Icc (a i) (b i) := by
    have hcl : IsClosed {y : EuclideanSpace ℝ (Fin 3) | ∀ i, y i ∈ Icc (a i) (b i)} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_Icc.preimage (hc i)
    refine hcl.closure_subset_iff.2 ?_ hyc
    exact fun z hz i => Ioo_subset_Icc_self (hz i)
  have hyx : ∀ i, |x i - y i| < 1 / (2 * 3 ^ (N + 1)) := fun i => by
    rw [abs_sub_comm]
    exact (hbox y hyI i).trans_le (min_le_right _ _)
  -- the coordinate of `y` that is a center is the one of `x`
  obtain rfl : i₀ = i := by
    by_contra hne
    exact notMem_middleThirds_of_center hx hne hk₀ N le_rfl
      (mem_middleThirds_of_abs_sub_lt hk (hx.1 i) (hyx i))
  have hkk : k = k₀ := by
    have h := hyx i₀
    rw [lt_div_iff₀ (by positivity), pow_succ] at h
    obtain ⟨h₁, h₂⟩ := abs_lt.1 (show |2 * (3 ^ N * 3) * (x i₀ - y i₀)| < 1 by
      rwa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (3 ^ N * 3)), mul_comm])
    have h₃ : (k₀ : ℝ) < k + 1 := by linarith
    have h₄ : (k : ℝ) < k₀ + 1 := by linarith
    have h₃' : k₀ < k + 1 := by exact_mod_cast h₃
    have h₄' : k < k₀ + 1 := by exact_mod_cast h₄
    lia
  subst hkk
  refine hyV fun j => ?_
  by_cases hj : i₀ = j
  · subst hj
    rw [mul_left_cancel₀ (by positivity) (hk.trans hk₀.symm)]
    exact ⟨hax i₀, hxb i₀⟩
  · have hyj := notMem_middleThirds_of_center hy hj hk
    refine ⟨(hyI j).1.lt_of_ne fun h => ha j ?_, (hyI j).2.lt_of_ne fun h => hb j ?_⟩
    · exact h ▸ ⟨hy.1 j, hyj⟩
    · exact h ▸ ⟨hy.1 j, hyj⟩

/-- The Menger sponge has small inductive dimension at most `1`. -/
theorem hasSmallInductiveDimensionLE_mengerCurve : HasSmallInductiveDimensionLE mengerCurve 1 := by
  let B : Set (Set mengerCurve) := {W | ∃ N : ℕ, ∃ a b : Fin 3 → ℝ,
    (∀ i, ∃ k : ℤ, 2 * 3 ^ N * a i = 2 * (k : ℝ) + 1) ∧
    (∀ i, ∃ k : ℤ, 2 * 3 ^ N * b i = 2 * (k : ℝ) + 1) ∧ W = {x | ∀ i, x.val i ∈ Ioo (a i) (b i)}}
  have hc : ∀ i, Continuous fun x : mengerCurve => x.val i := fun i => by fun_prop
  have hopen : ∀ a b : Fin 3 → ℝ, IsOpen {x : mengerCurve | ∀ i, x.val i ∈ Ioo (a i) (b i)} :=
    fun a b => by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (hc i)
  refine .succ 1 B (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_) ?_
  · rintro _ ⟨N, a, b, -, -, rfl⟩
    exact hopen a b
  · intro x U hxU hU
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
    obtain ⟨ε, hε, hεV⟩ := EuclideanSpace.exists_forall_abs_sub_lt (hV.mem_nhds hxU)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 3 : ℝ) < 1)
    have h3 : (0 : ℝ) < 3 ^ N := by positivity
    have hp : (0 : ℝ) < 2 * 3 ^ N := by positivity
    rw [one_div_pow, div_lt_iff₀ h3] at hN
    have h₁ := fun i => Int.floor_le (3 ^ N * x.val i)
    have h₂ := fun i => Int.lt_floor_add_one (3 ^ N * x.val i)
    refine ⟨_, ⟨N, fun i => (2 * (⌊3 ^ N * x.val i⌋ - 1 : ℤ) + 1) / (2 * 3 ^ N),
      fun i => (2 * (⌊3 ^ N * x.val i⌋ + 1 : ℤ) + 1) / (2 * 3 ^ N),
      fun i => ⟨_, mul_div_cancel₀ _ hp.ne'⟩, fun i => ⟨_, mul_div_cancel₀ _ hp.ne'⟩, rfl⟩,
      fun i => ⟨?_, ?_⟩, fun y hy => hεV _ fun i => ?_⟩
    · rw [div_lt_iff₀ hp]
      push_cast
      linarith [h₁ i]
    · rw [lt_div_iff₀ hp]
      push_cast
      linarith [h₂ i]
    · obtain ⟨hy₁, hy₂⟩ := hy i
      rw [div_lt_iff₀ hp] at hy₁
      rw [lt_div_iff₀ hp] at hy₂
      push_cast at hy₁ hy₂
      rw [abs_lt]
      constructor <;> refine lt_of_mul_lt_mul_left ?_ h3.le <;> linarith [h₁ i, h₂ i]
  · rintro _ ⟨N, a, b, ha, hb, rfl⟩
    have := zeroDimensionalSpace_mengerCurve_center N
    have hmem : ∀ x : frontier {x : mengerCurve | ∀ i, x.val i ∈ Ioo (a i) (b i)},
        x.val.val ∈ {x : EuclideanSpace ℝ (Fin 3) |
          x ∈ mengerCurve ∧ ∃ i, ∃ k : ℤ, 2 * 3 ^ N * x i = 2 * (k : ℝ) + 1} := by
      rintro ⟨x, hx⟩
      refine ⟨x.property, ?_⟩
      rw [(hopen a b).frontier_eq] at hx
      have hcl : IsClosed {x : mengerCurve | ∀ i, x.val i ∈ Icc (a i) (b i)} := by
        simp only [ofPred_forall]
        exact isClosed_iInter fun i => isClosed_Icc.preimage (hc i)
      have hxI : ∀ i, x.val i ∈ Icc (a i) (b i) := by
        refine hcl.closure_subset_iff.2 ?_ hx.1
        exact fun z hz i => Ioo_subset_Icc_self (hz i)
      by_contra! h
      refine hx.2 fun i => ⟨(hxI i).1.lt_of_ne fun h' => ?_, (hxI i).2.lt_of_ne fun h' => ?_⟩
      · obtain ⟨k, hk⟩ := ha i
        exact h i k (h' ▸ hk)
      · obtain ⟨k, hk⟩ := hb i
        exact h i k (h' ▸ hk)
    exact ((IsInducing.subtypeVal.comp IsInducing.subtypeVal).codRestrict
      hmem).hasSmallInductiveDimensionLT (zeroDimensionalSpace_def.1 this)

/-- `0` lies in no open middle third. -/
theorem zero_notMem_middleThirds (n : ℕ) : (0 : ℝ) ∉ middleThirds n := fun h => by
  obtain ⟨k, hk₁, hk₂⟩ := (mem_middleThirds_iff ⟨le_rfl, zero_le_one⟩).1 h
  rw [mul_zero] at hk₁ hk₂
  have h₁ : 3 * k + 1 < 0 := by exact_mod_cast hk₁
  have h₂ : 0 < 3 * k + 2 := by exact_mod_cast hk₂
  lia

/-- The Menger sponge does not have small inductive dimension less than `1`: it contains a
segment. -/
theorem not_hasSmallInductiveDimensionLT_mengerCurve :
    ¬ HasSmallInductiveDimensionLT mengerCurve 1 := by
  intro h
  let f : (Fin 1 → unitInterval) → EuclideanSpace ℝ (Fin 3) := fun t =>
    WithLp.toLp 2 fun i => if i = 0 then (t 0 : ℝ) else 0
  have hf : ∀ t i, f t i = if i = 0 then (t 0 : ℝ) else 0 := fun _ _ => rfl
  have hmem : ∀ t, f t ∈ mengerCurve := fun t => by
    refine ⟨fun i => ?_, fun n i j hij hi hj => ?_⟩
    · rw [hf]
      split_ifs
      · exact (t 0).property
      · exact ⟨le_rfl, zero_le_one⟩
    · rw [hf] at hi hj
      split_ifs at hi hj with h₁ h₂
      · exact hij (h₁.trans h₂.symm)
      · exact zero_notMem_middleThirds n hj
      · exact zero_notMem_middleThirds n hi
      · exact zero_notMem_middleThirds n hi
  have hcont : Continuous f := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    split_ifs <;> fun_prop)
  have hinj : Function.Injective fun t => (⟨f t, hmem t⟩ : mengerCurve) := fun s t hst => by
    have h0 := congrArg (fun x : mengerCurve => x.val 0) hst
    simp only [hf, ite_true] at h0
    exact funext fun i => by rw [Subsingleton.elim i 0]; exact Subtype.ext h0
  exact not_hasSmallInductiveDimensionLT_cube 1
    (((hcont.subtype_mk hmem).isClosedEmbedding hinj).isInducing.hasSmallInductiveDimensionLT h)

/-- **The Menger sponge has dimension one.** -/
theorem smallInductiveDimension_mengerCurve : smallInductiveDimension mengerCurve = 1 :=
  smallInductiveDimension_eq 1 hasSmallInductiveDimensionLE_mengerCurve
    not_hasSmallInductiveDimensionLT_mengerCurve

/-- The Menger sponge is compact. -/
theorem isCompact_mengerCurve : IsCompact mengerCurve := by
  have hc : ∀ i, Continuous fun y : EuclideanSpace ℝ (Fin 3) => y i := fun i => by fun_prop
  have hcube : IsCompact (WithLp.toLp 2 '' univ.pi fun _ : Fin 3 => Icc (0 : ℝ) 1) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  refine hcube.of_isClosed_subset ?_ fun x hx => ⟨WithLp.ofLp x, fun i _ => hx.1 i, rfl⟩
  simp only [mengerCurve, ofPred_and, ofPred_forall]
  refine (isClosed_iInter fun i => isClosed_Icc.preimage (hc i)).inter
    (isClosed_iInter fun n => isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_iInter fun _ => isClosed_imp ((isOpen_middleThirds n).preimage (hc i)) ?_)
  exact (isOpen_middleThirds n).isClosed_compl.preimage (hc j)

instance : CompactSpace mengerCurve := isCompact_iff_compactSpace.1 isCompact_mengerCurve

/-- The Menger sponge has covering dimension at most `1`. -/
theorem hasCoveringDimensionLE_mengerCurve : HasCoveringDimensionLE mengerCurve 1 :=
  HasSmallInductiveDimensionLT.hasCoveringDimensionLE hasSmallInductiveDimensionLE_mengerCurve
