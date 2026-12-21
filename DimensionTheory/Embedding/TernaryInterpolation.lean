module

public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Increasing functions with prescribed middle thirds

An increasing homeomorphism of an interval onto `[0, 1]` can be chosen so that the preimages of the
open middle thirds of every level are as small as one likes and lie close to points of a given dense
set.

* `middleThirds n`: the open middle thirds of level `n` of the interval `[0, 1]`.
* `exists_strictMono_continuous_extension`: an order isomorphism between two dense families of reals
  extends to a strictly increasing continuous function.
* `exists_strictMono_continuous_middleThirds`: for `A < B`, a dense set `D` and a positive number
  `ε F` for every finite set `F`, there is a strictly increasing continuous function `h` with
  `h A = 0` and `h B = 1` such that for every level `n` the points of `h⁻¹ (middleThirds n)` lie at
  distance less than `ε F` from a finite subset `F` of `D` that depends on `n`.
-/

@[expose] public section

open Set

/-- The open middle thirds of level `n`: the intervals `((3k+1)/3^(n+1), (3k+2)/3^(n+1))`,
`0 ≤ k < 3^n`. -/
noncomputable def middleThirds (n : ℕ) : Set ℝ :=
  ⋃ k : Fin (3 ^ n), Ioo ((3 * (k : ℕ) + 1 : ℝ) / 3 ^ (n + 1)) ((3 * (k : ℕ) + 2 : ℝ) / 3 ^ (n + 1))

/-- An order isomorphism `α p ↦ β p` between two dense families of real numbers extends to a
strictly increasing continuous function, namely `t ↦ sup {β p | α p ≤ t}`. -/
theorem exists_strictMono_continuous_extension {ι : Type*} {α β : ι → ℝ}
    (h : ∀ p q, α p ≤ α q ↔ β p ≤ β q) (hα : ∀ x y, x < y → ∃ p, x < α p ∧ α p < y)
    (hβ : ∀ x y, x < y → ∃ p, x < β p ∧ β p < y) :
    ∃ g : ℝ → ℝ, StrictMono g ∧ Continuous g ∧ ∀ p, g (α p) = β p := by
  let S : ℝ → Set ℝ := fun t ↦ β '' {p | α p ≤ t}
  have hlt : ∀ p q, α p < α q ↔ β p < β q := fun p q ↦ by
    rw [← not_le, ← not_le, h]
  have hne : ∀ t, (S t).Nonempty := fun t ↦ by
    obtain ⟨p, -, hp⟩ := hα (t - 1) t (sub_one_lt t)
    exact ⟨β p, p, hp.le, rfl⟩
  have hub : ∀ t q, t ≤ α q → β q ∈ upperBounds (S t) := by
    rintro t q hq _ ⟨p, hp, rfl⟩
    exact (h p q).1 (le_trans hp hq)
  have hbdd : ∀ t, BddAbove (S t) := fun t ↦ by
    obtain ⟨q, hq, -⟩ := hα t (t + 1) (lt_add_one t)
    exact ⟨β q, hub t q hq.le⟩
  have hle : ∀ t q, t ≤ α q → sSup (S t) ≤ β q := fun t q hq ↦ csSup_le (hne t) (hub t q hq)
  have hge : ∀ t p, α p ≤ t → β p ≤ sSup (S t) := fun t p hp ↦ le_csSup (hbdd t) ⟨p, hp, rfl⟩
  have hmono : StrictMono fun t ↦ sSup (S t) := fun t t' htt' ↦ by
    obtain ⟨p, hp, hp'⟩ := hα t t' htt'
    obtain ⟨q, hq, hq'⟩ := hα (α p) t' hp'
    exact ((hle t p hp.le).trans_lt ((hlt p q).1 hq)).trans_le (hge t' q hq'.le)
  have hval : ∀ p, sSup (S (α p)) = β p := fun p ↦ le_antisymm (hle _ p le_rfl) (hge _ p le_rfl)
  refine ⟨fun t ↦ sSup (S t), hmono, hmono.monotone.continuous_of_denseRange ?_, hval⟩
  refine dense_of_exists_between fun x y hxy ↦ ?_
  obtain ⟨p, hp, hp'⟩ := hβ x y hxy
  exact ⟨β p, ⟨α p, hval p⟩, hp, hp'⟩

/-- Increasing sequences `a n : ℤ → ℝ`, unbounded in both directions, whose steps are at most
`c n → 0`, form a dense family. -/
theorem exists_between_of_steps_tendsto_zero {a : ℕ → ℤ → ℝ} (hmono : ∀ n, StrictMono (a n))
    {c : ℕ → ℝ} (hstep : ∀ n j, a n (j + 1) - a n j ≤ c n)
    (hc : Filter.Tendsto c Filter.atTop (nhds 0)) (hbot : ∀ n x, ∃ j, a n j ≤ x)
    (htop : ∀ n x, ∃ j, x < a n j) (x y : ℝ) (hxy : x < y) :
    ∃ p : ℕ × ℤ, x < a p.1 p.2 ∧ a p.1 p.2 < y := by
  obtain ⟨n, hn⟩ := (hc.eventually (gt_mem_nhds (sub_pos.2 hxy))).exists
  obtain ⟨m, hm⟩ := htop n x
  obtain ⟨j, hj, hjmax⟩ := Int.exists_greatest_of_bdd (P := fun j ↦ a n j ≤ x)
    ⟨m, fun z hz ↦ ((hmono n).lt_iff_lt.1 (hz.trans_lt hm)).le⟩ (hbot n x)
  refine ⟨(n, j + 1), not_le.1 fun hle ↦ ?_, ?_⟩
  · exact absurd (hjmax _ hle) (by lia)
  · have := hstep n j
    linarith

/-- The step of the construction. A strictly increasing sequence `a : ℤ → ℝ` is refined to `a'` with
`a' (3j) = a j`: between `a j` and `a (j + 1)` a point `d` of the dense set `D` is chosen near the
middle, and `a' (3j + 1)`, `a' (3j + 2)` lie symmetrically on both sides of `d`, at distance at most
`ε F`, for the finite set `F` of the points `d` chosen for `0 ≤ j < N`. -/
theorem exists_ternary_refinement {D : Set ℝ} (hD : Dense D) {ε : Finset ℝ → ℝ} (hε : ∀ F, 0 < ε F)
    (N : ℕ) {a : ℤ → ℝ} (ha : StrictMono a) :
    ∃ a' : ℤ → ℝ, StrictMono a' ∧ (∀ j, a' (3 * j) = a j) ∧
      (∀ c, (∀ j, a (j + 1) - a j ≤ c) → ∀ j, a' (j + 1) - a' j ≤ 3 / 4 * c) ∧
      ∃ F : Finset ℝ, (F : Set ℝ) ⊆ D ∧ ∀ j : ℤ, 0 ≤ j → j < N → ∃ d ∈ F,
        ∀ t ∈ Ioo (a' (3 * j + 1)) (a' (3 * j + 2)), |t - d| < ε F := by
  have hpos : ∀ j, 0 < a (j + 1) - a j := fun j ↦ sub_pos.2 (ha (lt_add_one j))
  have hex : ∀ j, ∃ d ∈ D, a j + 3 / 8 * (a (j + 1) - a j) < d ∧
      d < a j + 5 / 8 * (a (j + 1) - a j) := fun j ↦ by
    obtain ⟨d, hd, h⟩ := hD.exists_between
      (show a j + 3 / 8 * (a (j + 1) - a j) < a j + 5 / 8 * (a (j + 1) - a j) by
        linarith [hpos j])
    exact ⟨d, hd, h⟩
  choose d hdD hd₁ hd₂ using hex
  let F : Finset ℝ := (Finset.Ico (0 : ℤ) N).image d
  let η : ℤ → ℝ := fun j ↦ min (ε F) ((a (j + 1) - a j) / 8)
  have hη : ∀ j, 0 < η j := fun j ↦ lt_min (hε F) (by linarith [hpos j])
  have hη' : ∀ j, η j ≤ (a (j + 1) - a j) / 8 := fun j ↦ min_le_right _ _
  let a' : ℤ → ℝ := fun k ↦
    if k % 3 = 0 then a (k / 3) else if k % 3 = 1 then d (k / 3) - η (k / 3)
      else d (k / 3) + η (k / 3)
  have h0 : ∀ j, a' (3 * j) = a j := fun j ↦ by
    have h₁ : 3 * j % 3 = 0 := by lia
    have h₂ : 3 * j / 3 = j := by lia
    simp only [a', h₁, h₂, ite_true]
  have h1 : ∀ j, a' (3 * j + 1) = d j - η j := fun j ↦ by
    have h₁ : (3 * j + 1) % 3 = 1 := by lia
    have h₂ : (3 * j + 1) / 3 = j := by lia
    simp only [a', h₁, h₂, ite_true, one_ne_zero, ite_false]
  have h2 : ∀ j, a' (3 * j + 2) = d j + η j := fun j ↦ by
    have h₁ : (3 * j + 2) % 3 = 2 := by lia
    have h₂ : (3 * j + 2) / 3 = j := by lia
    simp only [a', h₁, h₂, ite_false, two_ne_zero, OfNat.ofNat_ne_one]
  have h3 : ∀ j, a' (3 * j + 2 + 1) = a (j + 1) := fun j ↦ by
    rw [← h0]
    congr 1
    ring
  have hcases : ∀ k : ℤ, ∃ j, k = 3 * j ∨ k = 3 * j + 1 ∨ k = 3 * j + 2 := fun k ↦
    ⟨k / 3, by lia⟩
  refine ⟨a', strictMono_int_of_lt_succ fun k ↦ ?_, h0, fun c hc k ↦ ?_, F, ?_, fun j hj hjN ↦ ?_⟩
  · obtain ⟨j, rfl | rfl | rfl⟩ := hcases k
    · rw [h0, h1]
      linarith [hpos j, hη' j, hd₁ j]
    · rw [add_assoc, one_add_one_eq_two, h1, h2]
      linarith [hη j]
    · rw [h2, h3]
      linarith [hpos j, hη' j, hd₂ j]
  · obtain ⟨j, rfl | rfl | rfl⟩ := hcases k
    · rw [h0, h1]
      linarith [hc j, hη j, hd₂ j, hpos j]
    · rw [add_assoc, one_add_one_eq_two, h1, h2]
      linarith [hc j, hη' j, hpos j]
    · rw [h2, h3]
      linarith [hc j, hη j, hd₁ j, hpos j]
  · intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact hdD j
  · refine ⟨d j, Finset.mem_image_of_mem d (Finset.mem_Ico.2 ⟨hj, hjN⟩), fun t ht ↦ ?_⟩
    rw [h1, h2] at ht
    have : η j ≤ ε F := min_le_left _ _
    rw [abs_lt]
    constructor <;> linarith [ht.1, ht.2]

/-- An increasing homeomorphism of `[A, B]` onto `[0, 1]`, extended to `ℝ`, with small middle
thirds. Let `D` be dense and let `ε F` be a positive number for every finite set `F`. There is a
strictly increasing continuous function `h` with `h A = 0` and `h B = 1` such that for every level
`n` some finite subset `F` of `D` has the property that every point that `h` sends into the open
middle thirds of level `n` is at distance less than `ε F` from a point of `F`.

The preimages `a n j` of the points `j / 3 ^ n` are chosen level by level
(`exists_ternary_refinement`): the set `F` of level `n` is chosen after the levels before it, and
the length of the middle intervals of level `n` after `F`. -/
theorem exists_strictMono_continuous_middleThirds {A B : ℝ} (hAB : A < B) {D : Set ℝ}
    (hD : Dense D) {ε : Finset ℝ → ℝ} (hε : ∀ F, 0 < ε F) :
    ∃ h : ℝ → ℝ, StrictMono h ∧ Continuous h ∧ h A = 0 ∧ h B = 1 ∧
      ∀ n, ∃ F : Finset ℝ, (F : Set ℝ) ⊆ D ∧
        ∀ t, h t ∈ middleThirds n → ∃ d ∈ F, |t - d| < ε F := by
  choose! r hr₁ hr₂ hr₃ hr₄ using fun (N : ℕ) (a : ℤ → ℝ) (ha : StrictMono a) ↦
    exists_ternary_refinement hD hε N ha
  -- the points of level `n`
  let a : ℕ → ℤ → ℝ := fun n ↦ Nat.rec (fun j ↦ A + j * (B - A)) (fun n b ↦ r (3 ^ n) b) n
  have ha0 : ∀ j, a 0 j = A + j * (B - A) := fun _ ↦ rfl
  have has : ∀ n, a (n + 1) = r (3 ^ n) (a n) := fun _ ↦ rfl
  clear_value a
  have hBA : 0 < B - A := sub_pos.2 hAB
  have hmono : ∀ n, StrictMono (a n) := fun n ↦ by
    induction n with
    | zero =>
      intro i j hij
      rw [ha0, ha0]
      have : (i : ℝ) < j := Int.cast_lt.2 hij
      gcongr
    | succ n ih => exact has n ▸ hr₁ _ _ ih
  have hthree : ∀ n j, a (n + 1) (3 * j) = a n j := fun n j ↦ by
    rw [has, hr₂ _ _ (hmono n)]
  have hpow : ∀ m n j, a (n + m) (3 ^ m * j) = a n j := fun m n j ↦ by
    induction m with
    | zero => rw [pow_zero, one_mul, add_zero]
    | succ m ih => rw [pow_succ', mul_assoc, ← add_assoc, hthree, ih]
  have hstep : ∀ n j, a n (j + 1) - a n j ≤ (3 / 4) ^ n * (B - A) := fun n ↦ by
    induction n with
    | zero =>
      intro j
      rw [ha0, ha0, pow_zero, Int.cast_add, Int.cast_one]
      linarith
    | succ n ih =>
      rw [has, pow_succ', mul_assoc]
      exact hr₃ _ _ (hmono n) _ ih
  have hpos3 : ∀ n : ℕ, (0 : ℝ) < 3 ^ n := fun n ↦ pow_pos three_pos n
  -- the correspondence `a n j ↦ j / 3 ^ n` is increasing
  have hiff : ∀ p q : ℕ × ℤ, a p.1 p.2 ≤ a q.1 q.2 ↔
      (p.2 : ℝ) / 3 ^ p.1 ≤ (q.2 : ℝ) / 3 ^ q.1 := by
    rintro ⟨n, j⟩ ⟨m, k⟩
    simp only
    rw [← hpow m n j, ← hpow n m k, Nat.add_comm m n, (hmono _).le_iff_le,
      div_le_div_iff₀ (hpos3 n) (hpos3 m), ← Int.cast_le (R := ℝ)]
    push_cast
    rw [mul_comm, mul_comm (3 ^ n : ℝ)]
  have hden : ∀ x y, x < y → ∃ p : ℕ × ℤ, x < a p.1 p.2 ∧ a p.1 p.2 < y := by
    refine exists_between_of_steps_tendsto_zero hmono hstep ?_ (fun n x ↦ ?_) fun n x ↦ ?_
    · rw [← zero_mul (B - A)]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
    · refine ⟨3 ^ n * ⌊(x - A) / (B - A)⌋, ?_⟩
      have := hpow n 0 ⌊(x - A) / (B - A)⌋
      rw [zero_add] at this
      rw [this, ha0]
      have := (le_div_iff₀ hBA).1 (Int.floor_le ((x - A) / (B - A)))
      linarith
    · refine ⟨3 ^ n * (⌊(x - A) / (B - A)⌋ + 1), ?_⟩
      have := hpow n 0 (⌊(x - A) / (B - A)⌋ + 1)
      rw [zero_add] at this
      rw [this, ha0]
      have := (div_lt_iff₀ hBA).1 (Int.lt_floor_add_one ((x - A) / (B - A)))
      push_cast
      linarith
  have hden' : ∀ x y : ℝ, x < y →
      ∃ p : ℕ × ℤ, x < (p.2 : ℝ) / 3 ^ p.1 ∧ (p.2 : ℝ) / 3 ^ p.1 < y := by
    refine exists_between_of_steps_tendsto_zero (a := fun n j ↦ (j : ℝ) / 3 ^ n)
      (c := fun n ↦ (1 / 3 : ℝ) ^ n) (fun n i j hij ↦ ?_) (fun n j ↦ ?_) ?_ (fun n x ↦ ?_)
      fun n x ↦ ?_
    · exact div_lt_div_of_pos_right (Int.cast_lt.2 hij) (hpos3 n)
    · rw [← sub_div, Int.cast_add, Int.cast_one, add_sub_cancel_left, one_div_pow]
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    · exact ⟨⌊x * 3 ^ n⌋, (div_le_iff₀ (hpos3 n)).2 (Int.floor_le _)⟩
    · refine ⟨⌊x * 3 ^ n⌋ + 1, (lt_div_iff₀ (hpos3 n)).2 ?_⟩
      push_cast
      exact Int.lt_floor_add_one _
  obtain ⟨h, hh, hhc, hhv⟩ := exists_strictMono_continuous_extension
    (α := fun p : ℕ × ℤ ↦ a p.1 p.2) (β := fun p ↦ (p.2 : ℝ) / 3 ^ p.1) hiff hden hden'
  refine ⟨h, hh, hhc, ?_, ?_, fun n ↦ ?_⟩
  · have := hhv (0, 0)
    simpa only [ha0, Int.cast_zero, zero_mul, add_zero, zero_div] using this
  · have := hhv (0, 1)
    simpa only [ha0, Int.cast_one, one_mul, add_sub_cancel, pow_zero, div_one] using this
  · obtain ⟨F, hFD, hF⟩ := hr₄ (3 ^ n) (a n) (hmono n)
    refine ⟨F, hFD, fun t ht ↦ ?_⟩
    obtain ⟨k, hk₁, hk₂⟩ := mem_iUnion.1 ht
    obtain ⟨d, hd, hdt⟩ := hF (k : ℕ) (Int.natCast_nonneg _) (by exact_mod_cast k.2)
    refine ⟨d, hd, hdt t ⟨?_, ?_⟩⟩
    · rw [← has, ← hh.lt_iff_lt]
      refine (hhv (n + 1, 3 * ((k : ℕ) : ℤ) + 1)).trans_lt ?_
      push_cast
      exact hk₁
    · rw [← has, ← hh.lt_iff_lt]
      refine lt_of_lt_of_eq ?_ (hhv (n + 1, 3 * ((k : ℕ) : ℤ) + 2)).symm
      push_cast
      exact hk₂
