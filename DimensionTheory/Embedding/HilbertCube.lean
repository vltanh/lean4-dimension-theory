module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.UnitInterval

/-! # The Hilbert cube in the Hilbert space `ℓ²`

* `lp.separableSpace_nat`: `ℓᵖ` over `ℕ` is separable for `1 ≤ p < ∞`: the finite combinations of
  the unit sequences are dense.
* `exists_isEmbedding_hilbertCube_l2`: the map `x ↦ (xₙ / 2ⁿ)` embeds the Hilbert cube `[0, 1]^ℕ` in
  `ℓ²`. It is the sum of a uniformly convergent series of continuous maps, and it is injective on a
  compact space.
* `exists_isEmbedding_l2`: every separable metric space embeds in `ℓ²`, because it embeds in the
  Hilbert cube.

The last theorem is due to P. Urysohn (1924). He sends a point `x` to the sequence of the numbers
`dist x aₙ / n`, for a dense sequence `a` in a space of diameter at most `1`, and proves by
estimates that the map and its inverse are continuous. Mathlib's embedding in the Hilbert cube has
the same coordinates, up to the factors, and here the compactness of the cube replaces the second
estimate.

## References

* P. Urysohn, *Der Hilbertsche Raum als Urbild der metrischen Räume*, Math. Ann. 92 (1924), 302-304.
-/

@[expose] public section

open Set Topology TopologicalSpace unitInterval

/-- The space `ℓᵖ` of real sequences is separable for `1 ≤ p < ∞`. -/
theorem lp.separableSpace_nat (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    SeparableSpace (lp (fun _ : ℕ => ℝ) p) := by
  have hs : IsSeparable (Submodule.span ℝ (range fun n : ℕ => lp.single (E := fun _ => ℝ) p n 1) :
      Set (lp (fun _ : ℕ => ℝ) p)) := (countable_range _).isSeparable.span
  refine isSeparable_univ_iff.1 (hs.closure.mono fun f _ => ?_)
  refine mem_closure_of_tendsto (lp.hasSum_single hp f) (Filter.Eventually.of_forall fun s => ?_)
  refine Submodule.sum_mem _ fun n _ => ?_
  have : lp.single (E := fun _ => ℝ) p n (f n) = f n • lp.single (E := fun _ => ℝ) p n 1 := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self n))

/-- The Hilbert cube `[0, 1]^ℕ` embeds in the Hilbert space `ℓ²`, by `x ↦ (xₙ / 2ⁿ)`. -/
theorem exists_isEmbedding_hilbertCube_l2 :
    ∃ f : (ℕ → I) → lp (fun _ : ℕ => ℝ) 2, IsEmbedding f := by
  have hnorm : ∀ (n : ℕ) (x : ℕ → I),
      ‖lp.single (E := fun _ => ℝ) 2 n ((x n : ℝ) / 2 ^ n)‖ ≤ (1 / 2 : ℝ) ^ n := by
    intro n x
    rw [lp.norm_single (by norm_num), Real.norm_eq_abs, abs_of_nonneg (by
      have := (x n).property.1
      positivity), one_div, inv_pow, ← one_div]
    gcongr
    exact (x n).property.2
  have hsum : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n := summable_geometric_two
  have hcont : Continuous fun x : ℕ → I =>
      ∑' n, lp.single (E := fun _ => ℝ) 2 n ((x n : ℝ) / 2 ^ n) :=
    continuous_tsum (fun n => (lp.isometry_single n).continuous.comp (by fun_prop)) hsum hnorm
  refine ⟨_, (hcont.isClosedEmbedding fun x y hxy => funext fun k => ?_).isEmbedding⟩
  -- The `k`-th coordinate of the image of `x` is `x k / 2 ^ k`.
  have hcoord : ∀ x : ℕ → I,
      (∑' n, lp.single (E := fun _ => ℝ) 2 n ((x n : ℝ) / 2 ^ n)) k = (x k : ℝ) / 2 ^ k := by
    intro x
    have hs := (hsum.of_norm_bounded (hnorm · x)).hasSum
    have h1 : HasSum (fun n => lp.single (E := fun _ => ℝ) 2 n ((x n : ℝ) / 2 ^ n) k)
        ((∑' n, lp.single (E := fun _ => ℝ) 2 n ((x n : ℝ) / 2 ^ n)) k) :=
      hs.mapL (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 k)
    rw [h1.unique (hasSum_single k fun n hn => lp.single_apply_ne 2 n _ hn.symm),
      lp.single_apply_self]
  have h := congrArg (fun f : lp (fun _ : ℕ => ℝ) 2 => f k) hxy
  simp only [hcoord] at h
  exact Subtype.ext ((div_left_inj₀ (by positivity)).1 h)

/-- **Urysohn's theorem on the Hilbert space.** Every separable metric space embeds in `ℓ²`. -/
theorem exists_isEmbedding_l2 (X : Type*) [MetricSpace X] [SeparableSpace X] :
    ∃ f : X → lp (fun _ : ℕ => ℝ) 2, IsEmbedding f := by
  obtain ⟨g, hg⟩ := exists_isEmbedding_hilbertCube_l2
  obtain ⟨f, hf⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
  exact ⟨g ∘ f, hg.comp hf⟩
