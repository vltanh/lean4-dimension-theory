module

public import DimensionTheory.Embedding.Nobeling

/-! # Nöbeling's universal space

* `HasCoveringDimensionLE.exists_isEmbedding_ncard_rational_le`: every compact metric space of
  covering dimension at most `n` embeds in the set of the points of `ℝ^(2n+1)` that have at most `n`
  rational coordinates.

The points with at least `n + 1` rational coordinates form the union of countably many affine
subspaces of dimension `n`, and the embedding theorem of `DimensionTheory.Embedding.Nobeling` gives
an embedding that misses all of them.

## References

* G. Nöbeling, *Über eine n-dimensionale Universalmenge im R_{2n+1}*, Math. Ann. 104 (1931), 71-80.
* R. Engelking, *Dimension Theory*, North-Holland, 1978, Theorem 1.11.5.
-/

@[expose] public section

open Topology Module

/-- The coordinates with index in `s`, as a linear map. -/
private noncomputable def coordProj {N : ℕ} (s : Finset (Fin N)) :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] s → ℝ :=
  LinearMap.pi fun i => (EuclideanSpace.proj i.val : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).toLinearMap

private theorem coordProj_apply {N : ℕ} (s : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin N))
    (i : s) : coordProj s x i = x i := rfl

private theorem finrank_ker_coordProj {N : ℕ} (s : Finset (Fin N)) :
    s.card + finrank ℝ (coordProj s).ker = N := by
  have hs : (coordProj s).range = ⊤ := LinearMap.range_eq_top.2 fun g => by
    classical
    refine ⟨WithLp.toLp 2 fun i => if h : i ∈ s then g ⟨i, h⟩ else 0, funext fun i => ?_⟩
    rw [coordProj_apply]
    simp
  have h := (coordProj s).finrank_range_add_finrank_ker
  rwa [hs, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_coe,
    finrank_euclideanSpace_fin] at h

/-- **Nöbeling's universal space.** A compact metric space of covering dimension at most `n` embeds
in the set of the points of `ℝ^(2n+1)` with at most `n` rational coordinates. -/
theorem HasCoveringDimensionLE.exists_isEmbedding_ncard_rational_le {X : Type*} [MetricSpace X]
    [CompactSpace X] {n : ℕ} (h : HasCoveringDimensionLE X n) :
    ∃ f : X → EuclideanSpace ℝ (Fin (2 * n + 1)), IsEmbedding f ∧
      ∀ x, {i | ∃ q : ℚ, f x i = q}.ncard ≤ n := by
  -- the affine subspaces on which the coordinates with index in a set of `n + 1` indices have given
  -- rational values
  let T := {s : Finset (Fin (2 * n + 1)) // s.card = n + 1} × (Fin (2 * n + 1) → ℚ)
  let ℓ : T → AffineSubspace ℝ (EuclideanSpace ℝ (Fin (2 * n + 1))) := fun τ =>
    AffineSubspace.mk' (WithLp.toLp 2 fun i => (τ.2 i : ℝ)) (coordProj τ.1.val).ker
  have hℓ : ∀ τ, finrank ℝ (ℓ τ).direction ≤ n := fun τ => by
    rw [AffineSubspace.direction_mk']
    have := finrank_ker_coordProj τ.1.val
    rw [τ.1.property] at this
    lia
  have : Nonempty T := by
    obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (n := n + 1)
      (s := (Finset.univ : Finset (Fin (2 * n + 1)))) (by rw [Finset.card_fin]; lia)
    exact ⟨⟨s, hs⟩, 0⟩
  obtain ⟨u, hu⟩ := exists_surjective_nat T
  obtain ⟨f, hf, hfL⟩ := h.exists_isEmbedding_forall_notMem (fun i => ℓ (u i)) fun i => hℓ (u i)
  refine ⟨f, hf, fun x => ?_⟩
  by_contra! hlt
  obtain ⟨t, ht, htc⟩ := Set.exists_subset_card_eq (Nat.succ_le_of_lt hlt)
  choose! q hq using ht
  lift t to Finset (Fin (2 * n + 1)) using t.toFinite
  rw [Set.ncard_coe_finset] at htc
  obtain ⟨m, hm⟩ := hu (⟨t, htc⟩, q)
  refine hfL m x ?_
  rw [hm, AffineSubspace.mem_mk', LinearMap.mem_ker]
  funext i
  rw [coordProj_apply, vsub_eq_sub, PiLp.sub_apply, hq i.property]
  exact sub_self _
