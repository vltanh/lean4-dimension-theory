module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.UnitInterval

/-! # The Poincaré–Miranda theorem

A continuous map `f` from the cube `[0, 1]^ι` to `ℝ^ι` whose coordinate `f j` is nonpositive on the
face `x j = 0` and nonnegative on the face `x j = 1` has a zero. The theorem is named after
H. Poincaré and C. Miranda.

The proof is combinatorial, and was not taken from a source. Every point of the grid `{0, …, m}^ι`
carries, for every `j`, a label mod `2`, which is `0` on the face `x j = 0` and `1` on the face
`x j = m`. For every cell of the grid, take the sum over the monotone edge paths of the cell of the
product of the jumps of the labels along the path, the first label along the first edge, the second
along the second one, and so on (the cup product of the coboundaries of the labels). The discrete
Stokes formula and induction on the dimension show that these numbers add up to `1`, so that all
labels jump in some cell. Uniform continuity and compactness then give a zero.

* `PoincareMiranda.exists_cell`: the discrete theorem: in some cell of the grid every label takes
  both values.
* `exists_eq_zero_of_nonpos_of_nonneg`: the Poincaré–Miranda theorem.

## References

* W. Kulpa, *The Poincaré-Miranda theorem*, Amer. Math. Monthly 104 (1997), 545-550.
-/

@[expose] public section

open Finset

namespace PoincareMiranda

variable {ι : Type*} [DecidableEq ι] (lab : ι → (ι → ℕ) → ZMod 2)

/-- The sum over the monotone edge paths that start at `x` and use every direction of `J` at most
once, one edge for each member of the list, of the product of the jumps along the path: the label of
the first member of the list along the first edge, that of the second along the second edge, and so
on. -/
def pathSum : List ι → Finset ι → (ι → ℕ) → ZMod 2
  | [], _, _ => 1
  | j :: l, J, x => ∑ a ∈ J, (lab j (x + Pi.single a 1) + lab j x) *
      pathSum l (J.erase a) (x + Pi.single a 1)

/-- A symmetric function mod `2` adds up to zero over the ordered pairs of distinct elements. -/
theorem sum_offDiag_eq_zero (J : Finset ι) (f : ι → ι → ZMod 2) (hf : ∀ a b, f a b = f b a) :
    ∑ a ∈ J, ∑ b ∈ J.erase a, f a b = 0 := by
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ _
    simp only [hf b a]
    exact CharTwo.add_self_eq_zero _
  · rintro ⟨a, b⟩ h _ h'
    simp only [mem_sigma, mem_erase] at h
    exact h.2.1 (congrArg Sigma.fst h')
  · rintro ⟨a, b⟩ h
    simp only [mem_sigma, mem_erase] at h ⊢
    exact ⟨h.2.2, Ne.symm h.2.1, h.1⟩
  · rintro ⟨a, b⟩ _
    rfl

/-- The sums over paths form a cocycle: the faces of a cell of one dimension more add up to zero. -/
theorem sum_pathSum_eq_zero (l : List ι) (J : Finset ι) (x : ι → ℕ) :
    ∑ a ∈ J, (pathSum lab l (J.erase a) (x + Pi.single a 1) + pathSum lab l (J.erase a) x) = 0 := by
  induction l generalizing J x with
  | nil =>
    refine Finset.sum_eq_zero fun a _ => ?_
    simp only [pathSum]
    exact CharTwo.add_self_eq_zero _
  | cons j l ih =>
    have key : ∀ a ∈ J, pathSum lab (j :: l) (J.erase a) (x + Pi.single a 1) +
        pathSum lab (j :: l) (J.erase a) x =
        (∑ b ∈ J.erase a, (lab j (x + Pi.single a 1 + Pi.single b 1) + lab j (x + Pi.single a 1) +
          (lab j (x + Pi.single b 1) + lab j x)) *
          pathSum lab l ((J.erase a).erase b) (x + Pi.single a 1 + Pi.single b 1)) +
        ∑ b ∈ J.erase a, (lab j (x + Pi.single b 1) + lab j x) *
          (pathSum lab l ((J.erase b).erase a) (x + Pi.single b 1 + Pi.single a 1) +
            pathSum lab l ((J.erase b).erase a) (x + Pi.single b 1)) := by
      intro a _
      simp only [pathSum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.erase_right_comm (a := b) (b := a), add_right_comm x (Pi.single b 1)]
      generalize lab j (x + Pi.single a 1 + Pi.single b 1) = p
      generalize lab j (x + Pi.single a 1) = q
      generalize lab j (x + Pi.single b 1) = r
      generalize lab j x = s
      generalize pathSum lab l _ (x + Pi.single a 1 + Pi.single b 1) = t
      generalize pathSum lab l _ (x + Pi.single b 1) = u
      have h2 : ∀ z : ZMod 2, z + z = 0 := CharTwo.add_self_eq_zero
      linear_combination -(h2 ((r + s) * t))
    rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, sum_offDiag_eq_zero, zero_add]
    · rw [Finset.sum_comm' (t' := J) (s' := fun b => J.erase b)]
      · refine Finset.sum_eq_zero fun b _ => ?_
        rw [← Finset.mul_sum, ih, mul_zero]
      · intro a b
        simp only [mem_erase]
        tauto
    · intro a b
      rw [Finset.erase_right_comm (a := a) (b := b), add_right_comm x (Pi.single a 1)]
      ring

/-- The discrete Stokes formula: the sum over the paths of a cell is the sum over its faces of the
first label times the sum over the paths of the face with the remaining labels. -/
theorem pathSum_cons_eq (j : ι) (l : List ι) (J : Finset ι) (x : ι → ℕ) :
    pathSum lab (j :: l) J x = ∑ a ∈ J,
      (lab j (x + Pi.single a 1) * pathSum lab l (J.erase a) (x + Pi.single a 1) +
        lab j x * pathSum lab l (J.erase a) x) := by
  have h : ∀ a ∈ J, lab j (x + Pi.single a 1) * pathSum lab l (J.erase a) (x + Pi.single a 1) +
        lab j x * pathSum lab l (J.erase a) x =
      (lab j (x + Pi.single a 1) + lab j x) * pathSum lab l (J.erase a) (x + Pi.single a 1) +
        lab j x * (pathSum lab l (J.erase a) (x + Pi.single a 1) +
          pathSum lab l (J.erase a) x) := by
    intro a _
    have h2 : ∀ z : ZMod 2, z + z = 0 := CharTwo.add_self_eq_zero
    linear_combination -(h2 (lab j x * pathSum lab l (J.erase a) (x + Pi.single a 1)))
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, ← Finset.mul_sum, sum_pathSum_eq_zero,
    mul_zero, add_zero, pathSum]

/-- The sum over paths vanishes on a cell in a hyperplane on which one of the labels is constant. -/
theorem pathSum_eq_zero {a : ι} {l : List ι} (ha : a ∈ l) {J : Finset ι} (haJ : a ∉ J)
    {x : ι → ℕ} (hx : ∀ y : ι → ℕ, y a = x a → lab a y = lab a x) : pathSum lab l J x = 0 := by
  induction l generalizing J x with
  | nil => simp at ha
  | cons j l ih =>
    rw [pathSum]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hba : b ≠ a := fun h => haJ (h ▸ hb)
    have hxa : (x + Pi.single b 1 : ι → ℕ) a = x a := by simp [Pi.single_eq_of_ne hba.symm]
    by_cases hj : j = a
    · subst hj
      rw [hx _ hxa, CharTwo.add_self_eq_zero, zero_mul]
    · rw [ih ((List.mem_cons.1 ha).resolve_left (Ne.symm hj)) (fun h => haJ (mem_of_mem_erase h)),
        mul_zero]
      intro y hy
      rw [hx y (hy.trans hxa), hx _ hxa]

/-- If the sum over the paths of a cell is not zero, every label of the list jumps in the cell. -/
theorem exists_jump {l : List ι} {J : Finset ι} {x : ι → ℕ} (h : pathSum lab l J x ≠ 0) {j : ι}
    (hj : j ∈ l) : ∃ u v : ι → ℕ, (∀ i, x i ≤ u i ∧ u i ≤ x i + if i ∈ J then 1 else 0) ∧
      (∀ i, x i ≤ v i ∧ v i ≤ x i + if i ∈ J then 1 else 0) ∧ lab j u ≠ lab j v := by
  induction l generalizing J x with
  | nil => simp at hj
  | cons k l ih =>
    rw [pathSum] at h
    obtain ⟨a, haJ, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hstep : ∀ i, (x + Pi.single a 1 : ι → ℕ) i = x i + if i = a then 1 else 0 := fun i => by
      simp [Pi.single_apply]
    by_cases hk : j = k
    · subst hk
      refine ⟨x + Pi.single a 1, x, fun i => ?_, fun i => ⟨le_rfl, Nat.le_add_right _ _⟩, ?_⟩
      · rw [hstep]
        by_cases hi : i = a
        · simp [hi, haJ]
        · simp [hi]
      · intro h'
        rw [h', CharTwo.add_self_eq_zero, zero_mul] at ha
        exact ha rfl
    · obtain ⟨u, v, hu, hv, huv⟩ :=
        ih (right_ne_zero_of_mul ha) ((List.mem_cons.1 hj).resolve_left hk)
      have aux : ∀ w : ι → ℕ, (∀ i, (x + Pi.single a 1 : ι → ℕ) i ≤ w i ∧
          w i ≤ (x + Pi.single a 1 : ι → ℕ) i + if i ∈ J.erase a then 1 else 0) →
          ∀ i, x i ≤ w i ∧ w i ≤ x i + if i ∈ J then 1 else 0 := by
        intro w hw i
        have := hw i
        rw [hstep] at this
        by_cases hi : i = a
        · subst hi
          simp only [haJ, mem_erase, ne_eq, not_true_eq_false, false_and, ite_true,
            ite_false] at this ⊢
          omega
        · simp only [hi, mem_erase, ne_eq, not_false_eq_true, true_and, ite_false] at this ⊢
          omega
      exact ⟨u, v, aux u hu, aux v hv, huv⟩

section Box

variable [Fintype ι] (m : ℕ)

/-- The lower corners of the cells in the directions `J` of the face of the grid on which all
coordinates outside `J` are `m`. -/
def box (J : Finset ι) : Finset (ι → ℕ) :=
  Fintype.piFinset fun a => if a ∈ J then range m else {m}

theorem mem_box {J : Finset ι} {x : ι → ℕ} :
    x ∈ box m J ↔ ∀ a, if a ∈ J then x a < m else x a = m := by
  simp only [box, Fintype.mem_piFinset]
  refine forall_congr' fun a => ?_
  split_ifs <;> simp

/-- Telescoping in the direction `a`. -/
theorem sum_box {J : Finset ι} {a : ι} (ha : a ∈ J) (h : (ι → ℕ) → ZMod 2) :
    ∑ x ∈ box m J, (h (x + Pi.single a 1) + h x) =
      ∑ x ∈ box m (J.erase a), (h x + h (Function.update x a 0)) := by
  have h1 : ∑ x ∈ box m J, (h (x + Pi.single a 1) + h x) = ∑ x ∈ box m (J.erase a),
      ∑ t ∈ range m, (h (Function.update x a (t + 1)) + h (Function.update x a t)) := by
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun x => (Function.update x a m, x a))
      (fun p => Function.update p.1 a p.2) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_box] at hx
      simp only [mem_product, mem_box, mem_range]
      refine ⟨fun b => ?_, by simpa [ha] using hx a⟩
      by_cases hb : b = a
      · simp [hb]
      · simpa [hb] using hx b
    · rintro ⟨x, t⟩ hx
      simp only [mem_product, mem_box, mem_range] at hx ⊢
      intro b
      by_cases hb : b = a
      · subst hb
        simpa [ha] using hx.2
      · simpa [hb] using hx.1 b
    · intro x _
      simp
    · rintro ⟨x, t⟩ hx
      simp only [mem_product, mem_box, mem_range] at hx
      have := hx.1 a
      simp only [mem_erase, ne_eq, not_true_eq_false, false_and, ite_false] at this
      simp [← this]
    · intro x _
      congr 2
      · ext b
        by_cases hb : b = a
        · subst hb; simp
        · simp [hb]
      · simp
  rw [h1]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxa : x a = m := by
    have := (mem_box m).1 hx a
    simpa using this
  have := Finset.sum_range_sub (fun t => h (Function.update x a t)) m
  simp only [CharTwo.sub_eq_add] at this
  rw [this, ← hxa, Function.update_eq_self]

/-- The sums over the paths of the cells of the grid add up to `1`. -/
theorem sum_box_pathSum (h0 : ∀ j x, x j = 0 → lab j x = 0) (h1 : ∀ j x, x j = m → lab j x = 1)
    {l : List ι} (hl : l.Nodup) {J : Finset ι} (hJ : ∀ a, a ∈ l ↔ a ∈ J) :
    ∑ x ∈ box m J, pathSum lab l J x = 1 := by
  induction l generalizing J with
  | nil =>
    have hJ0 : J = ∅ := by
      ext a
      simp [← hJ a]
    have : box m J = {fun _ => m} := by
      ext x
      simp [mem_box, hJ0, funext_iff]
    rw [this, sum_singleton, pathSum]
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    have hjJ : j ∈ J := (hJ j).1 List.mem_cons_self
    simp only [pathSum_cons_eq]
    rw [Finset.sum_comm, ← Finset.add_sum_erase J _ hjJ,
      Finset.sum_eq_zero (s := J.erase j), add_zero]
    · rw [sum_box m hjJ fun x => lab j x * pathSum lab l (J.erase j) x]
      rw [← ih hl.2 (J := J.erase j)]
      · refine Finset.sum_congr rfl fun x hx => ?_
        have hxj : x j = m := by simpa using (mem_box m).1 hx j
        rw [h1 j x hxj, h0 j (Function.update x j 0) (by simp), one_mul, zero_mul, add_zero]
      · intro a
        rw [mem_erase, ← hJ a, List.mem_cons]
        constructor
        · rintro h
          exact ⟨fun h' => hl.1 (h' ▸ h), Or.inr h⟩
        · rintro ⟨h, h'⟩
          exact h'.resolve_left h
    · intro a ha
      rw [mem_erase] at ha
      have hal : a ∈ l := (List.mem_cons.1 ((hJ a).2 ha.2)).resolve_left ha.1
      rw [sum_box m ha.2 fun x => lab j x * pathSum lab l (J.erase a) x]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxa : x a = m := by simpa using (mem_box m).1 hx a
      rw [pathSum_eq_zero lab hal (notMem_erase a J), pathSum_eq_zero lab hal (notMem_erase a J)]
      · simp
      · intro y hy
        rw [Function.update_self] at hy
        rw [h0 a y hy, h0 a _ (Function.update_self ..)]
      · intro y hy
        rw [h1 a y (hy.trans hxa), h1 a x hxa]

omit [DecidableEq ι] [Fintype ι] in
/-- The discrete Poincaré–Miranda theorem: if the label `j` is `0` on the face `x j = 0` and `1` on
the face `x j = m` of the grid, then in some cell of the grid every label takes both values. -/
theorem exists_cell [Finite ι] (h0 : ∀ j x, x j = 0 → lab j x = 0)
    (h1 : ∀ j x, x j = m → lab j x = 1) :
    ∃ x : ι → ℕ, (∀ i, x i < m) ∧ ∀ j, ∃ u v : ι → ℕ, (∀ i, x i ≤ u i ∧ u i ≤ x i + 1) ∧
      (∀ i, x i ≤ v i ∧ v i ≤ x i + 1) ∧ lab j u = 0 ∧ lab j v = 1 := by
  classical
  cases nonempty_fintype ι
  have h := sum_box_pathSum lab m h0 h1 (l := univ.toList) (nodup_toList _) (J := univ) (by simp)
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  refine ⟨x, fun i => by simpa using (mem_box m).1 hx i, fun j => ?_⟩
  obtain ⟨u, v, hu, hv, huv⟩ := exists_jump lab hne (mem_toList.2 (mem_univ j))
  simp only [mem_univ, ite_true] at hu hv
  have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h2 (lab j u) with hu0 | hu1 <;> rcases h2 (lab j v) with hv0 | hv1
  · exact absurd (hu0.trans hv0.symm) huv
  · exact ⟨u, v, hu, hv, hu0, hv1⟩
  · exact ⟨v, u, hv, hu, hv0, hu1⟩
  · exact absurd (hu1.trans hv1.symm) huv

end Box

section Cube

open Set

variable {ι : Type*} [Fintype ι]

/-- The point `x / m` of the cube, for a point `x` of the grid. -/
noncomputable def gridPoint (m : ℕ) (x : ι → ℕ) : ι → unitInterval :=
  fun j => projIcc 0 1 zero_le_one ((x j : ℝ) / m)

theorem dist_gridPoint_le {m : ℕ} {x u : ι → ℕ}
    (hu : ∀ i, x i ≤ u i ∧ u i ≤ x i + 1) : dist (gridPoint m x) (gridPoint m u) ≤ 1 / m := by
  rw [dist_pi_le_iff (by positivity)]
  intro i
  have h := (LipschitzWith.projIcc (zero_le_one (α := ℝ))).dist_le_mul
    ((x i : ℝ) / m) ((u i : ℝ) / m)
  refine h.trans ?_
  have h1 : (x i : ℝ) ≤ u i := by exact_mod_cast (hu i).1
  have h2 : (u i : ℝ) ≤ x i + 1 := by exact_mod_cast (hu i).2
  rw [NNReal.coe_one, one_mul, Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  gcongr
  rw [abs_le]
  constructor <;> linarith

/-- Under the hypotheses of the Poincaré–Miranda theorem the map takes arbitrarily small values. -/
theorem exists_dist_le {f : (ι → unitInterval) → ι → ℝ} (hf : Continuous f)
    (h0 : ∀ x j, x j = 0 → f x j ≤ 0) (h1 : ∀ x j, x j = 1 → 0 ≤ f x j) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, dist (f x) 0 ≤ ε := by
  classical
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hf) ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  set m : ℕ := n + 1 with hm
  have hmδ : 1 / (m : ℝ) < δ := by simpa [hm] using hn
  have hm0 : (m : ℝ) ≠ 0 := by rw [hm]; positivity
  let lab : ι → (ι → ℕ) → ZMod 2 := fun j x =>
    if x j = 0 then 0 else if x j = m ∨ 0 ≤ f (gridPoint m x) j then 1 else 0
  obtain ⟨x, -, hx⟩ := exists_cell lab m (fun j x h => by simp [lab, h])
    (fun j x h => by simp [lab, h, hm])
  refine ⟨gridPoint m x, (dist_pi_le_iff hε.le).2 fun j => ?_⟩
  obtain ⟨u, v, hu, hv, hu0, hv1⟩ := hx j
  have hfu : f (gridPoint m u) j ≤ 0 := by
    by_cases huj : u j = 0
    · exact h0 _ j (by simp [gridPoint, huj])
    · by_contra h
      have : u j = m ∨ 0 ≤ f (gridPoint m u) j := Or.inr (not_le.1 h).le
      simp [lab, huj, this] at hu0
  have hfv : 0 ≤ f (gridPoint m v) j := by
    by_cases hvm : v j = m
    · exact h1 _ j (by simp [gridPoint, hvm, hm0])
    · by_contra h
      simp [lab, hvm, h] at hv1
  have hxu := (dist_le_pi_dist _ _ j).trans (hδf ((dist_gridPoint_le hu).trans_lt hmδ)).le
  have hxv := (dist_le_pi_dist _ _ j).trans (hδf ((dist_gridPoint_le hv).trans_lt hmδ)).le
  rw [Real.dist_eq, abs_le] at hxu hxv
  rw [Pi.zero_apply, Real.dist_eq, sub_zero, abs_le]
  constructor <;> linarith [hxu.1, hxu.2, hxv.1, hxv.2]

end Cube

end PoincareMiranda

/-- **The Poincaré–Miranda theorem.** A continuous map from the cube `[0, 1]^ι` to `ℝ^ι` whose
coordinate `j` is nonpositive on the face `x j = 0` and nonnegative on the face `x j = 1`, for every
`j`, has a zero. -/
theorem exists_eq_zero_of_nonpos_of_nonneg {ι : Type*} [Finite ι]
    {f : (ι → unitInterval) → ι → ℝ} (hf : Continuous f) (h0 : ∀ x j, x j = 0 → f x j ≤ 0)
    (h1 : ∀ x j, x j = 1 → 0 ≤ f x j) : ∃ x, f x = 0 := by
  cases nonempty_fintype ι
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (hf.dist (continuous_const (y := (0 : ι → ℝ)))).continuousOn
  refine ⟨x, ?_⟩
  by_contra hne
  obtain ⟨y, hy⟩ := PoincareMiranda.exists_dist_le hf h0 h1 (half_pos (dist_pos.2 hne))
  have hxy : dist (f x) 0 ≤ dist (f y) 0 := hx (Set.mem_univ y)
  linarith [dist_pos.2 hne]
