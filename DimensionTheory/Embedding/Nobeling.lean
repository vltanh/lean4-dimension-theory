module

public import DimensionTheory.Defs
public import DimensionTheory.Embedding.GeneralPosition
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas

/-! # Nöbeling's embedding theorem

A compact metric space of dimension at most `n` embeds in `ℝ^(2n+1)`, and the embedding can avoid
countably many given affine subspaces of dimension at most `n`.

* `HasCoveringDimensionLE.exists_dist_le_forall_notMem`: every continuous map of `X` into a normed
  space of dimension at least `2n + 1` is approximated uniformly by maps that identify only points
  at distance less than `ε` and miss a given affine subspace of dimension at most `n`.
* `HasCoveringDimensionLE.dense_isEmbedding_forall_notMem`: the embeddings that avoid the given
  subspaces are dense in the space of continuous maps.
* `HasCoveringDimensionLE.exists_isEmbedding_forall_notMem`: the embedding theorem.

K. Menger (1926) stated the theorem without the subspaces and proved it for `n = 1`. G. Nöbeling
(1931) proved it for separable metric spaces, with an image that misses the planes on which `n + 1`
coordinates have given rational values, by a sequence of maps that converges to an embedding. The
proof here, by the Baire category theorem, is due to W. Hurewicz (1933) and is the one of Theorems
1.11.4 and 1.11.5 in R. Engelking's *Dimension Theory*: the maps of `X` into `ℝ^(2n+1)` that
identify only points at distance less than `ε`, and those that miss one subspace, form dense open
sets.

## References

* G. Nöbeling, *Über eine n-dimensionale Universalmenge im R_{2n+1}*, Math. Ann. 104 (1931), 71-80.
* W. Hurewicz, *Über Abbildungen von endlichdimensionalen Räumen auf Teilmengen Cartesischer Räume*,
  Sitzungsber. Preuss. Akad. Wiss., Phys.-Math. Kl. (1933), 754-768.
* R. Engelking, *Dimension Theory*, North-Holland, 1978, Section 1.11.
-/

@[expose] public section

open Topology Module

variable {X : Type*} [MetricSpace X] [CompactSpace X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- The continuous maps of a compact metric space that identify only points at distance less than
`ε` form an open set. -/
theorem ContinuousMap.isOpen_setOf_forall_dist_lt (ε : ℝ) :
    IsOpen {g : C(X, E) | ∀ x y, g x = g y → dist x y < ε} := by
  have hK : IsCompact {z : X × X | ε ≤ dist z.1 z.2} :=
    (isClosed_le continuous_const continuous_dist).isCompact
  rw [isOpen_iff_eventually]
  intro g hg
  have h : ∀ᶠ g' : C(X, E) in 𝓝 g, ∀ z ∈ {z : X × X | ε ≤ dist z.1 z.2}, g' z.1 ≠ g' z.2 := by
    refine hK.eventually_forall_of_forall_eventually fun z hz ↦ ?_
    have hc₁ : Continuous fun q : C(X, E) × (X × X) ↦ q.1 q.2.1 := by fun_prop
    have hc₂ : Continuous fun q : C(X, E) × (X × X) ↦ q.1 q.2.2 := by fun_prop
    exact (isOpen_ne_fun hc₁ hc₂).mem_nhds fun heq ↦ (hg z.1 z.2 heq).not_ge hz
  filter_upwards [h] with g' hg' x y hxy
  by_contra hlt
  exact hg' (x, y) (not_lt.1 hlt) hxy

/-- The approximation step of Nöbeling's theorem. Let `X` be a compact metric space of covering
dimension at most `n`, `f` a continuous map of `X` into a normed space of dimension at least
`2n + 1`, and `L` an affine subspace of dimension at most `n`. Arbitrarily close to `f` there is a
map that identifies only points at distance less than `ε` and misses `L`.

The map is `∑ j, φ j • p j` for a partition of unity `φ` subordinate to a cover by small sets of
which at most `n + 1` have a common point, and points `p j` in general position close to the values
of `f` on these sets. -/
theorem HasCoveringDimensionLE.exists_dist_le_forall_notMem [FiniteDimensional ℝ E] {n : ℕ}
    (h : HasCoveringDimensionLE X n) (hE : 2 * n + 1 ≤ finrank ℝ E) (L : AffineSubspace ℝ E)
    (hL : finrank ℝ L.direction ≤ n) (f : C(X, E)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ g : C(X, E), dist f g ≤ δ ∧ (∀ x y, g x = g y → dist x y < ε) ∧ ∀ x, g x ∉ L := by
  classical
  -- a finite cover by small balls, its shrinking, and a partition of unity
  obtain ⟨η, hη, hfη⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (δ / 2) (half_pos hδ)
  obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X))
    (lt_min hη (half_pos hε))
  let e := ht.toFinset.equivFin.symm
  let c : Fin ht.toFinset.card → X := fun j ↦ (e j).val
  have hcovc : ⋃ j, Metric.ball (c j) (min η (ε / 2)) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcov (Set.mem_univ x))
    refine Set.mem_iUnion.2 ⟨e.symm ⟨y, ht.mem_toFinset.2 hy⟩, ?_⟩
    simp only [c, Equiv.apply_symm_apply]
    exact hxy
  obtain ⟨V, hVo, hVU, hV, hVn⟩ := h _ _ (fun _ ↦ Metric.isOpen_ball) hcovc
  obtain ⟨φ, hφ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V hVo hV.ge
  have hφV : ∀ j x, φ j x ≠ 0 → x ∈ V j := fun j x hx ↦ hφ j (subset_tsupport _ hx)
  have hφ1 : ∀ x, ∑ j, φ j x = 1 := fun x ↦ by
    rw [← finsum_eq_sum_of_fintype]
    exact φ.sum_eq_one (Set.mem_univ x)
  -- the points in general position, and the map
  obtain ⟨p, hp, hp₁, hp₂⟩ := exists_generalPosition hE L hL (fun j ↦ f (c j)) (half_pos hδ)
  let g : C(X, E) := ⟨fun x ↦ ∑ j, φ j x • p j, by fun_prop⟩
  have hg : ∀ x, g x = ∑ j, φ j x • p j := fun _ ↦ rfl
  -- the indices that count at a point
  let s : X → Finset (Fin ht.toFinset.card) := fun x ↦ {j | φ j x ≠ 0}
  have hs : ∀ x j, j ∉ s x → φ j x = 0 := fun x j hj ↦ by
    simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hj
  have hs' : ∀ x j, j ∈ s x → φ j x ≠ 0 := fun x j hj ↦ (Finset.mem_filter.1 hj).2
  have hcard : ∀ x, (s x).card ≤ n + 1 := fun x ↦ by
    by_contra! hlt
    have hx : x ∈ ⋂ i ∈ s x, V i := Set.mem_iInter₂.2 fun j hj ↦ hφV j x (hs' x j hj)
    rw [hVn _ hlt] at hx
    exact hx
  refine ⟨g, (ContinuousMap.dist_le hδ.le).2 fun x ↦ ?_, fun x y hxy ↦ ?_, fun x hx ↦ ?_⟩
  · have hsub : g x - f x = ∑ j, φ j x • (p j - f x) := by
      rw [hg]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hφ1, one_smul]
    rw [dist_comm, dist_eq_norm, hsub]
    calc ‖∑ j, φ j x • (p j - f x)‖ ≤ ∑ j, φ j x * δ := by
          refine norm_sum_le_of_le _ fun j _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (φ.nonneg j x)]
          by_cases hj : φ j x = 0
          · rw [hj, zero_mul, zero_mul]
          · refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg j x)
            have hx := hVU j (hφV j x hj)
            have h₂ : dist (f (c j)) (f x) < δ / 2 := by
              refine hfη ?_
              rw [dist_comm]
              exact (Metric.mem_ball.1 hx).trans_le (min_le_left _ _)
            rw [← dist_eq_norm]
            linarith [dist_triangle (p j) (f (c j)) (f x), hp j]
      _ = δ := by rw [← Finset.sum_mul, hφ1, one_mul]
  · have hsum : ∀ z, s z ⊆ s x ∪ s y → ∑ j ∈ s x ∪ s y, φ j z = 1 := fun z hz ↦ by
      rw [← hφ1 z]
      exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ hs z j fun hj' ↦ hj (hz hj')
    have hsum' : ∀ z, s z ⊆ s x ∪ s y → ∑ j ∈ s x ∪ s y, φ j z • p j = g z := fun z hz ↦ by
      rw [hg]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      rw [hs z j fun hj' ↦ hj (hz hj'), zero_smul]
    have hzero := hp₁ (s x ∪ s y)
      (by linarith [Finset.card_union_le (s x) (s y), hcard x, hcard y])
      (fun j ↦ φ j x - φ j y)
      (by rw [Finset.sum_sub_distrib, hsum x Finset.subset_union_left,
        hsum y Finset.subset_union_right, sub_self])
      (by simp only [sub_smul]
          rw [Finset.sum_sub_distrib, hsum' x Finset.subset_union_left,
            hsum' y Finset.subset_union_right, hxy, sub_self])
    obtain ⟨j, hj⟩ := φ.exists_pos (Set.mem_univ x)
    have hjs : j ∈ s x := Finset.mem_filter.2 ⟨Finset.mem_univ j, hj.ne'⟩
    have hjy : φ j y ≠ 0 := by
      rw [← sub_eq_zero.1 (hzero j (Finset.mem_union_left _ hjs))]
      exact hj.ne'
    have h₁ := (Metric.mem_ball.1 (hVU j (hφV j x hj.ne'))).trans_le (min_le_right _ _)
    have h₂ := (Metric.mem_ball.1 (hVU j (hφV j y hjy))).trans_le (min_le_right _ _)
    linarith [dist_triangle_right x y (c j)]
  · refine hp₂ (s x) (hcard x) (fun j ↦ φ j x) ?_ ?_
    · rw [← hφ1 x]
      exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ hs x j hj
    · have : ∑ j ∈ s x, φ j x • p j = g x := by
        rw [hg]
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        rw [hs x j hj, zero_smul]
      rw [this]
      exact hx

/-- **The embeddings are dense.** Let `X` be a compact metric space of covering dimension at most
`n`, and let countably many affine subspaces of dimension at most `n` be given in a normed space of
dimension at least `2n + 1`. The topological embeddings of `X` whose image misses all of them are
dense in the space of continuous maps, for uniform convergence. -/
theorem HasCoveringDimensionLE.dense_isEmbedding_forall_notMem [FiniteDimensional ℝ E] {n : ℕ}
    (h : HasCoveringDimensionLE X n) (hE : 2 * n + 1 ≤ finrank ℝ E) (L : ℕ → AffineSubspace ℝ E)
    (hL : ∀ i, finrank ℝ (L i).direction ≤ n) :
    Dense {f : C(X, E) | IsEmbedding f ∧ ∀ i x, f x ∉ L i} := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let G : ℕ → Set C(X, E) := fun i ↦
    {g | ∀ x y, g x = g y → dist x y < 1 / ((i : ℝ) + 1)} ∩ {g | Set.MapsTo g Set.univ (L i)ᶜ}
  have hGo : ∀ i, IsOpen (G i) := fun i ↦
    (ContinuousMap.isOpen_setOf_forall_dist_lt _).inter
      (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ
        (AffineSubspace.isClosed_of_finiteDimensional (L i)).isOpen_compl)
  have hGd : ∀ i, Dense (G i) := fun i ↦ by
    refine Metric.dense_iff.2 fun f r hr ↦ ?_
    obtain ⟨g, hg, hg₁, hg₂⟩ := h.exists_dist_le_forall_notMem hE (L i) (hL i) f
      (Nat.one_div_pos_of_nat (α := ℝ) (n := i)) (half_pos hr)
    refine ⟨g, ?_, hg₁, fun x _ ↦ hg₂ x⟩
    rw [Metric.mem_ball, dist_comm]
    exact hg.trans_lt (half_lt_self hr)
  refine (dense_iInter_of_isOpen_nat hGo hGd).mono fun f hf ↦ ?_
  rw [Set.mem_iInter] at hf
  have hinj : Function.Injective f := fun x y hxy ↦ by
    by_contra hne
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
    exact lt_asymm hi ((hf i).1 x y hxy)
  exact ⟨(f.continuous.isClosedEmbedding hinj).isEmbedding, fun i x ↦ (hf i).2 (Set.mem_univ x)⟩

/-- **The embedding theorem of Menger and Nöbeling**, for arbitrary subspaces. A compact metric
space of covering dimension at most `n` has a topological embedding into `ℝ^(2n+1)` whose image
misses each of countably many given affine subspaces of dimension at most `n`. -/
theorem HasCoveringDimensionLE.exists_isEmbedding_forall_notMem {X : Type*} [MetricSpace X]
    [CompactSpace X] {n : ℕ} (h : HasCoveringDimensionLE X n)
    (L : ℕ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin (2 * n + 1))))
    (hL : ∀ i, Module.finrank ℝ (L i).direction ≤ n) :
    ∃ f : X → EuclideanSpace ℝ (Fin (2 * n + 1)), IsEmbedding f ∧ ∀ i x, f x ∉ L i :=
  let ⟨f, hf⟩ := (h.dense_isEmbedding_forall_notMem finrank_euclideanSpace_fin.ge L hL).nonempty
  ⟨f, hf⟩
