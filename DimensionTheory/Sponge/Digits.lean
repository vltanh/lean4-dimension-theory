module

public import DimensionTheory.Defs

/-! # The Menger sponge in ternary digits

* `mem_middleThirds_iff`: a number `t` of `[0, 1]` lies in the open middle thirds of level `n` if
  and only if `3k + 1 < 3^(n+1) t < 3k + 2` for an integer `k`.
* `eq_one_of_ofDigits_mem_middleThirds`: then the digit `n` of every ternary expansion of `t` is
  `1`.
* `exists_ofDigits_eq`: conversely, `t` has a ternary expansion of which the digit `n` is `1` only
  if `t` lies in the open middle thirds of level `n`. An end point of a middle third, which has two
  expansions, gets the one that ends in `0222…` or `2000…`, not in `1000…` or `1222…`.
* `mem_mengerCurve_iff_exists_digits`: the Menger sponge consists of the points of `ℝ³` whose
  coordinates have ternary expansions with at most one digit `1` at every place.

K. Menger builds the sponge from the unit cube: divide it into `27` cubes, remove the one in the
middle and the six that share a face with it, and repeat this in each of the cubes that are left.
The cubes removed are those that have at least two middle digits. A point is never removed if and
only if it lies, for every `n`, in a closed cube of side `3^(-n)` that is left at the step `n`, and
the digits of these cubes are the expansions of the theorem.

## References

* K. Menger, *Allgemeine Räume und Cartesische Räume, zweite Mitteilung*, Proc. Akad. Amsterdam 29
  (1926), 1125-1128.
-/

@[expose] public section

open Set Real

/-- A number `t` of `[0, 1]` lies in the open middle thirds of level `n` if and only if
`3k + 1 < 3^(n+1) t < 3k + 2` for an integer `k`. -/
theorem mem_middleThirds_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {n : ℕ} :
    t ∈ middleThirds n ↔
      ∃ k : ℤ, 3 * (k : ℝ) + 1 < 3 ^ (n + 1) * t ∧ 3 ^ (n + 1) * t < 3 * (k : ℝ) + 2 := by
  have h3 : (0 : ℝ) < 3 ^ (n + 1) := by positivity
  simp only [middleThirds, mem_iUnion, mem_Ioo, div_lt_iff₀ h3, lt_div_iff₀ h3, mul_comm t]
  refine ⟨fun ⟨k, hk⟩ => ⟨(k : ℕ), by simpa using hk⟩, fun ⟨k, hk₁, hk₂⟩ => ?_⟩
  have h0 : 0 ≤ k := by
    have : (0 : ℝ) < 3 * k + 2 := (mul_nonneg h3.le ht.1).trans_lt hk₂
    have : (0 : ℤ) < 3 * k + 2 := by exact_mod_cast this
    lia
  lift k to ℕ using h0
  have h1 : k < 3 ^ n := by
    have : 3 * (k : ℝ) + 1 < 3 ^ (n + 1) := by
      refine (by simpa using hk₁ : 3 * (k : ℝ) + 1 < 3 ^ (n + 1) * t).trans_le ?_
      exact mul_le_of_le_one_right h3.le ht.2
    have : 3 * k + 1 < 3 ^ (n + 1) := by exact_mod_cast this
    lia
  exact ⟨⟨k, h1⟩, by simpa using hk₁, by simpa using hk₂⟩

/-- The part of a ternary expansion before the place `n` is an integer divided by `3 ^ n`. -/
theorem exists_int_eq_pow_mul_sum_ofDigitsTerm (d : ℕ → Fin 3) (n : ℕ) :
    ∃ K : ℤ, (3 : ℝ) ^ n * ∑ i ∈ Finset.range n, ofDigitsTerm d i = K := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨3 * K + (d n : ℕ), ?_⟩
    rw [Finset.sum_range_succ, mul_add, pow_succ', mul_assoc, hK, ofDigitsTerm]
    push_cast
    field_simp
    ring

/-- If the number with the ternary digits `d` lies in the open middle thirds of level `n`, then the
digit `d n` is `1`. -/
theorem eq_one_of_ofDigits_mem_middleThirds {d : ℕ → Fin 3} {n : ℕ}
    (h : ofDigits d ∈ middleThirds n) : d n = 1 := by
  obtain ⟨k, hk₁, hk₂⟩ := (mem_middleThirds_iff ⟨ofDigits_nonneg d, ofDigits_le_one d⟩).1 h
  obtain ⟨K, hK⟩ := exists_int_eq_pow_mul_sum_ofDigitsTerm d n
  have hd : (3 : ℝ) ^ (n + 1) * ofDigits d =
      3 * K + (d n : ℕ) + ofDigits fun i => d (i + (n + 1)) := by
    rw [ofDigits_eq_sum_add_ofDigits d (n + 1), Finset.sum_range_succ, mul_add, mul_add, pow_succ',
      mul_assoc, hK, ofDigitsTerm]
    push_cast
    field_simp
    ring
  rw [hd] at hk₁ hk₂
  have h0 := ofDigits_nonneg fun i => d (i + (n + 1))
  have h1 := ofDigits_le_one fun i => d (i + (n + 1))
  have h₁ : (3 * k + 1 : ℝ) < 3 * K + (d n : ℕ) + 1 := by linarith
  have h₂ : (3 * K + (d n : ℕ) : ℝ) < 3 * k + 2 := by linarith
  have h₁' : 3 * k + 1 < 3 * K + ((d n : ℕ) : ℤ) + 1 := by exact_mod_cast h₁
  have h₂' : 3 * K + ((d n : ℕ) : ℤ) < 3 * k + 2 := by exact_mod_cast h₂
  have := (d n).isLt
  exact Fin.ext (by simp only [Fin.val_one]; lia)

/-- Every number `t` of `[0, 1]` has a ternary expansion of which the digit `n` is `1` only if `t`
lies in the open middle thirds of level `n`. With the remainder `s` (at first `s = t`), the next
digit is `0` if `s ≤ 1/3`, `2` if `s ≥ 2/3`, and `1` otherwise. -/
theorem exists_ofDigits_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ d : ℕ → Fin 3, t = ofDigits d ∧ ∀ n, d n = 1 → t ∈ middleThirds n := by
  let δ : ℝ → Fin 3 := fun s => if s ≤ 1 / 3 then 0 else if s < 2 / 3 then 1 else 2
  let s : ℕ → ℝ := fun n => Nat.rec t (fun _ s => 3 * s - (δ s : ℕ)) n
  have hs0 : s 0 = t := rfl
  have hs : ∀ n, s (n + 1) = 3 * s n - (δ (s n) : ℕ) := fun _ => rfl
  clear_value s
  have hs01 : ∀ n, s n ∈ Icc (0 : ℝ) 1 := fun n => by
    induction n with
    | zero => rwa [hs0]
    | succ n ih =>
      obtain ⟨h0, h1⟩ := ih
      rw [hs]
      simp only [δ]
      split_ifs with h h' <;> constructor <;> norm_num <;> linarith
  have hsum : ∀ n, t = ∑ i ∈ Finset.range n, ofDigitsTerm (fun i => δ (s i)) i +
      ((3 : ℝ) ^ n)⁻¹ * s n := fun n => by
    induction n with
    | zero => simp [hs0]
    | succ n ih =>
      rw [Finset.sum_range_succ, hs, add_assoc]
      refine ih.trans (congrArg _ ?_)
      rw [ofDigitsTerm, pow_succ]
      push_cast
      field_simp
      ring
  refine ⟨fun n => δ (s n), ?_, fun n hn => ?_⟩
  · have hle : ∀ n : ℕ, |t - ofDigits fun n => δ (s n)| ≤ (1 / 3 : ℝ) ^ n := fun n => by
      rw [ofDigits_eq_sum_add_ofDigits _ n]
      nth_rw 1 [hsum n]
      have h0 := ofDigits_nonneg fun i => δ (s (i + n))
      have h1 := ofDigits_le_one fun i => δ (s (i + n))
      have h2 := hs01 n
      have hp : (0 : ℝ) < (3 ^ n)⁻¹ := by positivity
      rw [Nat.cast_ofNat, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hp, one_div,
        inv_pow]
      refine mul_le_of_le_one_right hp.le (abs_le.2 ⟨?_, ?_⟩) <;> linarith [h2.1, h2.2]
    have hlim : Filter.Tendsto (fun n : ℕ => (1 / 3 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' hlim hle))
  · obtain ⟨K, hK⟩ := exists_int_eq_pow_mul_sum_ofDigitsTerm (fun i => δ (s i)) n
    have h3 : (3 : ℝ) ^ (n + 1) * t = 3 * K + 3 * s n := by
      rw [pow_succ', mul_assoc]
      nth_rw 1 [hsum n]
      rw [mul_add, hK, mul_inv_cancel_left₀ (by positivity)]
      ring
    refine (mem_middleThirds_iff ht).2 ⟨K, ?_⟩
    rw [h3]
    simp only [δ] at hn
    split_ifs at hn with h h'
    · exact absurd hn (by decide)
    · constructor <;> linarith
    · exact absurd hn (by decide)

/-- **The Menger sponge in ternary digits.** A point of `ℝ³` lies in the Menger sponge if and only
if its coordinates have ternary expansions `0.d₀d₁d₂…` (`Real.ofDigits`) such that at every place
at most one of them has the digit `1`. -/
theorem mem_mengerCurve_iff_exists_digits {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ mengerCurve ↔ ∃ d : Fin 3 → ℕ → Fin 3, (∀ i, x i = ofDigits (d i)) ∧
      ∀ n i j, i ≠ j → d i n = 1 → d j n ≠ 1 := by
  constructor
  · rintro ⟨hx, h⟩
    choose d hd hd₁ using fun i => exists_ofDigits_eq (hx i)
    exact ⟨d, hd, fun n i j hij hi hj => h n i j hij (hd₁ i n hi) (hd₁ j n hj)⟩
  · rintro ⟨d, hd, h⟩
    refine ⟨fun i => hd i ▸ ⟨ofDigits_nonneg _, ofDigits_le_one _⟩, fun n i j hij hi hj => ?_⟩
    rw [hd] at hi hj
    exact h n i j hij (eq_one_of_ofDigits_mem_middleThirds hi)
      (eq_one_of_ofDigits_mem_middleThirds hj)
