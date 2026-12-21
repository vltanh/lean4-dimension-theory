module

public import DimensionTheory.Defs
public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Covering dimension and small inductive dimension

* `HasCoveringDimensionLE.of_isClosed`: the covering dimension of a closed subspace is at most that
  of the space.
* `HasCoveringDimensionLE.of_iUnion_isClosed`: the finite sum theorem: a space that is the union of
  finitely many closed subspaces of covering dimension at most `n` has covering dimension at most
  `n`.
* `HasSmallInductiveDimensionLT.hasCoveringDimensionLE`: the covering dimension of a compact metric
  space is at most its small inductive dimension.

E. Čech (1933) proved the sum theorem for countably many closed subspaces of a normal space. The
finite case holds without a separation axiom, by a shorter argument, which is used here: shrink the
cover on one of the subspaces after the other.

The comparison of the two dimensions follows K. Menger (1929), in the proof of his Satz IV
(pp. 428-430). Cover the space by finitely many basic sets, of which each lies in a member of the
given cover, and make them disjoint one after the other. What they leave of the space is covered by
their frontiers, on which, by induction and the sum theorem, the given cover can be shrunk so that
`n + 1` members have no common point. With the disjoint sets this gives a cover of which `n + 2`
members have no common point. Menger applies the sum theorem for the inductive dimension to the
union of the frontiers, and here it is the one for the covering dimension.

## References

* E. Čech, *Příspěvek k teorii dimense*, Časopis Pěst. Mat. Fys. 62 (1933), 277-291.
* K. Menger, *Zur Dimensions- und Kurventheorie*, Monatsh. Math. Phys. 36 (1929), 411-432.
-/

@[expose] public section

open Set

/-- The covers in the definition of the covering dimension may be indexed by any finite type. -/
theorem HasCoveringDimensionLE.exists_shrinking {X : Type*} [TopologicalSpace X] {n : ℕ}
    (h : HasCoveringDimensionLE X n) {ι : Type*} [Finite ι] {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ U i) ∧ ⋃ i, V i = univ ∧
      ∀ s : Finset ι, n + 1 < s.card → ⋂ i ∈ s, V i = ∅ := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨V, hVo, hVU, hVc, hV⟩ := h k (U ∘ e.symm) (fun i => hU _)
    ((e.symm.surjective.iUnion_comp U).trans hcov)
  refine ⟨V ∘ e, fun i => hVo _, fun i => ?_, (e.surjective.iUnion_comp V).trans hVc,
    fun s hs => ?_⟩
  · simpa using hVU (e i)
  · refine eq_empty_of_forall_notMem fun x hx => ?_
    refine eq_empty_iff_forall_notMem.1 (hV (s.map e.toEmbedding) (by simpa using hs)) x
      (mem_iInter₂.2 fun i hi => ?_)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    exact mem_iInter₂.1 hx j hj

/-- The covering dimension of a closed subspace is at most that of the space. -/
theorem HasCoveringDimensionLE.of_isClosed {X : Type*} [TopologicalSpace X] {n : ℕ}
    (h : HasCoveringDimensionLE X n) {F : Set X} (hF : IsClosed F) :
    HasCoveringDimensionLE F n := by
  intro k U hU hcov
  choose W hW hWU using fun i => isOpen_induced_iff.1 (hU i)
  have hc : ⋃ o : Option (Fin k), o.elim Fᶜ W = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ F
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov.ge (mem_univ (⟨x, hx⟩ : F)))
      rw [← hWU i] at hi
      exact mem_iUnion.2 ⟨some i, hi⟩
    · exact mem_iUnion.2 ⟨none, hx⟩
  obtain ⟨V, hVo, hVU, hVc, hV⟩ := h.exists_shrinking (U := fun o : Option (Fin k) => o.elim Fᶜ W)
    (by rintro (_ | i); exacts [hF.isOpen_compl, hW i]) hc
  refine ⟨fun i => Subtype.val ⁻¹' V (some i), fun i => (hVo _).preimage continuous_subtypeVal,
    fun i x hx => ?_, eq_univ_of_forall fun x => ?_, fun s hs => ?_⟩
  · rw [← hWU i]
    exact hVU (some i) hx
  · obtain ⟨_ | i, hi⟩ := mem_iUnion.1 (hVc.ge (mem_univ (x : X)))
    · exact absurd x.property (hVU none hi)
    · exact mem_iUnion.2 ⟨i, hi⟩
  · refine eq_empty_of_forall_notMem fun x hx => ?_
    refine eq_empty_iff_forall_notMem.1
      (hV (s.map Function.Embedding.some) (by simpa using hs)) (x : X) ?_
    simpa using hx

/-- An open cover can be shrunk so that more than `n + 1` members have no common point in a given
closed subspace of covering dimension at most `n`. -/
theorem HasCoveringDimensionLE.exists_shrinking_on {X : Type*} [TopologicalSpace X] {n : ℕ}
    {F : Set X} (hF : IsClosed F) (h : HasCoveringDimensionLE F n) {ι : Type*} [Finite ι]
    {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ U i) ∧ ⋃ i, V i = univ ∧
      ∀ s : Finset ι, n + 1 < s.card → ∀ x ∈ F, ∃ i ∈ s, x ∉ V i := by
  obtain ⟨V, hVo, hVU, hVc, hV⟩ := h.exists_shrinking
    (U := fun i => (Subtype.val ⁻¹' U i : Set F)) (fun i => (hU i).preimage continuous_subtypeVal)
    (by rw [← preimage_iUnion, hcov, preimage_univ])
  choose W hW hWV using fun i => isOpen_induced_iff.1 (hVo i)
  have hmem : ∀ i (x : F), x ∈ V i ↔ (x : X) ∈ W i := fun i x => by rw [← hWV i]; rfl
  refine ⟨fun i => U i ∩ (W i ∪ Fᶜ), fun i => (hU i).inter ((hW i).union hF.isOpen_compl),
    fun i => inter_subset_left, eq_univ_of_forall fun x => ?_, fun s hs x hx => ?_⟩
  · by_cases hx : x ∈ F
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hVc.ge (mem_univ (⟨x, hx⟩ : F)))
      exact mem_iUnion.2 ⟨i, hVU i hi, Or.inl ((hmem i _).1 hi)⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov.ge (mem_univ x))
      exact mem_iUnion.2 ⟨i, hi, Or.inr hx⟩
  · by_contra! hc
    refine eq_empty_iff_forall_notMem.1 (hV s hs) (⟨x, hx⟩ : F)
      (mem_iInter₂.2 fun i hi => (hmem i _).2 ?_)
    exact (hc i hi).2.resolve_right fun h' => h' hx

/-- An open cover can be shrunk so that more than `n + 1` members have no common point in any of
finitely many given closed subspaces of covering dimension at most `n`. -/
theorem HasCoveringDimensionLE.exists_shrinking_on_iUnion {X : Type*} [TopologicalSpace X] {n : ℕ}
    {κ : Type*} [Finite κ] {F : κ → Set X} (hF : ∀ j, IsClosed (F j))
    (h : ∀ j, HasCoveringDimensionLE (F j) n) {ι : Type*} [Finite ι] {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ U i) ∧ ⋃ i, V i = univ ∧
      ∀ s : Finset ι, n + 1 < s.card → ∀ j, ∀ x ∈ F j, ∃ i ∈ s, x ∉ V i := by
  classical
  cases nonempty_fintype κ
  have key : ∀ t : Finset κ, ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ U i) ∧
      ⋃ i, V i = univ ∧ ∀ s : Finset ι, n + 1 < s.card → ∀ j ∈ t, ∀ x ∈ F j, ∃ i ∈ s, x ∉ V i := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨U, hU, fun i => Subset.rfl, hcov, by simp⟩
    | insert j t _ ih =>
      obtain ⟨V, hVo, hVU, hVc, hV⟩ := ih
      obtain ⟨W, hWo, hWV, hWc, hW⟩ := (h j).exists_shrinking_on (hF j) hVo hVc
      refine ⟨W, hWo, fun i => (hWV i).trans (hVU i), hWc, fun s hs l hl x hx => ?_⟩
      rcases Finset.mem_insert.1 hl with rfl | hl
      · exact hW s hs x hx
      · obtain ⟨i, hi, hxi⟩ := hV s hs l hl x hx
        exact ⟨i, hi, fun h' => hxi (hWV i h')⟩
  obtain ⟨V, hVo, hVU, hVc, hV⟩ := key Finset.univ
  exact ⟨V, hVo, hVU, hVc, fun s hs j => hV s hs j (Finset.mem_univ j)⟩

/-- The finite sum theorem for the covering dimension: shrink a given cover on one closed subspace
after the other. -/
theorem HasCoveringDimensionLE.of_iUnion_isClosed {X : Type*} [TopologicalSpace X] {n m : ℕ}
    {F : Fin m → Set X} (hF : ∀ i, IsClosed (F i)) (hcov : ⋃ i, F i = univ)
    (h : ∀ i, HasCoveringDimensionLE (F i) n) : HasCoveringDimensionLE X n := by
  intro k U hU hUc
  obtain ⟨V, hVo, hVU, hVc, hV⟩ := HasCoveringDimensionLE.exists_shrinking_on_iUnion hF h hU hUc
  refine ⟨V, hVo, hVU, hVc, fun s hs => eq_empty_of_forall_notMem fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov.ge (mem_univ x))
  obtain ⟨i, hi, hxi⟩ := hV s hs j x hj
  exact hxi (mem_iInter₂.1 hx i hi)

/-- In a metric space, open sets can be shrunk without changing their traces on a closed subspace
`F` so that finitely many of them have a common point only if they have one in `F`: take the points
that are nearer to `F` than to the part of `F` outside the given open set. -/
theorem exists_shrinking_same_trace {X : Type*} [PseudoEMetricSpace X] {F : Set X}
    (hF : IsClosed F) {ι : Type*} {V : ι → Set X} (hV : ∀ i, IsOpen (V i)) :
    ∃ W : ι → Set X, (∀ i, IsOpen (W i)) ∧ (∀ i, W i ⊆ V i) ∧ (∀ i, ∀ x ∈ F, x ∈ V i → x ∈ W i) ∧
      ∀ s : Finset ι, s.Nonempty → (∀ x ∈ F, ∃ i ∈ s, x ∉ V i) → ∀ x, ∃ i ∈ s, x ∉ W i := by
  refine ⟨fun i => V i ∩ {x | Metric.infEDist x F < Metric.infEDist x (F \ V i)},
    fun i => (hV i).inter (isOpen_lt Metric.continuous_infEDist Metric.continuous_infEDist),
    fun i => inter_subset_left, fun i x hxF hxV => ⟨hxV, ?_⟩, fun s hs hsF x => ?_⟩
  · rw [mem_ofPred_eq, Metric.infEDist_zero_of_mem hxF, pos_iff_ne_zero, ne_eq,
      ← Metric.mem_iff_infEDist_zero_of_closed (hF.sdiff (hV i))]
    exact fun h => h.2 hxV
  · by_contra! hc
    have h1 : Metric.infEDist x F < s.inf fun i => Metric.infEDist x (F \ V i) := by
      obtain ⟨i, hi⟩ := hs
      exact (Finset.lt_inf_iff (((hc i hi).2 : _ < _).trans_le le_top)).2 fun i hi => (hc i hi).2
    obtain ⟨y, hyF, hy⟩ := Metric.infEDist_lt_iff.1 h1
    obtain ⟨i, hi, hyi⟩ := hsF y hyF
    exact absurd (Metric.infEDist_le_edist_of_mem (x := x) (⟨hyF, hyi⟩ : y ∈ F \ V i))
      (not_le.2 (hy.trans_le (Finset.inf_le hi)))

/-- A compact metric space of small inductive dimension at most `n` has covering dimension at most
`n`: shrink a given finite open cover on the frontiers of finitely many basic sets, and add the
disjoint open sets into which these frontiers divide the space. -/
theorem HasSmallInductiveDimensionLT.hasCoveringDimensionLE {X : Type*} [MetricSpace X]
    [CompactSpace X] {n : ℕ} (h : HasSmallInductiveDimensionLT X (n + 1)) :
    HasCoveringDimensionLE X n := by
  induction n using Nat.strong_induction_on generalizing X with
  | _ n ih =>
  intro k U hU hUc
  obtain ⟨b, hb, hfr⟩ : ∃ b : Set (Set X), TopologicalSpace.IsTopologicalBasis b ∧
      ∀ B ∈ b, HasSmallInductiveDimensionLT (frontier B) n := by
    cases h with
    | succ _ b hb hfr => exact ⟨b, hb, hfr⟩
  have hx : ∀ x : X, ∃ i, ∃ B ∈ b, x ∈ B ∧ closure B ⊆ U i := fun x => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hUc.ge (mem_univ x))
    obtain ⟨B, hB, hxB, hBU⟩ := hb.exists_closure_subset ((hU i).mem_nhds hi)
    exact ⟨i, B, hB, hxB, hBU⟩
  choose φ B hBb hxB hBU using hx
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover B
    fun x _ => (hb.isOpen (hBb x)).mem_nhds (hxB x)
  replace ht : ∀ x : X, ∃ j ∈ t, x ∈ B j := fun x => by simpa using ht.2 (mem_univ x)
  -- number the chosen basic sets
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin t
  let c : Fin m → X := fun j => e.symm j
  replace ht : ∀ x : X, ∃ j, x ∈ B (c j) := fun x => by
    obtain ⟨j, hj, hxj⟩ := ht x
    exact ⟨e ⟨j, hj⟩, by simpa [c] using hxj⟩
  -- shrink the cover on the frontiers
  obtain ⟨V, hVo, hVU, hVc, hV⟩ : ∃ V : Fin k → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ U i) ∧
      ⋃ i, V i = univ ∧ ∀ s : Finset (Fin k), n < s.card → ∀ j, ∀ x ∈ frontier (B (c j)),
        ∃ i ∈ s, x ∉ V i := by
    cases n with
    | zero =>
      refine ⟨U, hU, fun i => Subset.rfl, hUc, fun s _ j x hxj => ?_⟩
      exact (hasSmallInductiveDimensionLT_zero_iff.1 (hfr _ (hBb (c j)))).elim ⟨x, hxj⟩
    | succ n =>
      refine HasCoveringDimensionLE.exists_shrinking_on_iUnion (fun j => isClosed_frontier)
        (fun j => ?_) hU hUc
      have : CompactSpace (frontier (B (c j))) := isCompact_iff_compactSpace.1
        isClosed_frontier.isCompact
      exact ih n n.lt_succ_self (hfr _ (hBb (c j)))
  obtain ⟨W, hWo, hWV, hVW, hW⟩ := exists_shrinking_same_trace
    (isClosed_iUnion_of_finite fun j => isClosed_frontier (s := B (c j))) hVo
  replace hW : ∀ s : Finset (Fin k), n < s.card → ∀ x, ∃ i ∈ s, x ∉ W i := fun s hs =>
    hW s (Finset.card_pos.1 (Nat.zero_lt_of_lt hs)) fun x hx => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      exact hV s hs j x hj
  -- the disjoint open sets outside the frontiers
  let C : Fin m → Set X := fun j => B (c j) \ ⋃ i : {i // i < j}, closure (B (c i))
  have hCo : ∀ j, IsOpen (C j) := fun j =>
    (hb.isOpen (hBb _)).sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  have hCd : ∀ i j, i < j → ∀ x, x ∈ C i → x ∉ C j := fun i j hij x hi hj =>
    hj.2 (mem_iUnion.2 ⟨⟨i, hij⟩, subset_closure hi.1⟩)
  have hCd' : ∀ i j x, x ∈ C i → x ∈ C j → i = j := fun i j x hi hj => by
    rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd hj (hCd i j hij x hi)
    · exact hij
    · exact absurd hi (hCd j i hij x hj)
  refine ⟨fun i => W i ∪ ⋃ j : {j // φ (c j) = i}, C j,
    fun i => (hWo i).union (isOpen_iUnion fun _ => hCo _), fun i => ?_,
    eq_univ_of_forall fun x => ?_, fun s hs => eq_empty_of_forall_notMem fun x hx => ?_⟩
  · refine union_subset ((hWV i).trans (hVU i)) (iUnion_subset ?_)
    rintro ⟨j, rfl⟩
    exact sdiff_subset.trans (subset_closure.trans (hBU _))
  · by_cases hxF : ∃ j, x ∈ frontier (B (c j))
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hVc.ge (mem_univ x))
      exact mem_iUnion.2 ⟨i, Or.inl (hVW i x (mem_iUnion.2 hxF) hi)⟩
    · push Not at hxF
      obtain ⟨j0, hj0⟩ := ht x
      obtain ⟨j, hj, hmin⟩ := wellFounded_lt.has_min {j | x ∈ closure (B (c j))}
        ⟨j0, subset_closure hj0⟩
      refine mem_iUnion.2 ⟨φ (c j), Or.inr (mem_iUnion.2 ⟨⟨j, rfl⟩, ?_, ?_⟩)⟩
      · by_contra hxj
        exact hxF j ⟨hj, by rwa [(hb.isOpen (hBb _)).interior_eq]⟩
      · rw [mem_iUnion]
        rintro ⟨⟨i, hi⟩, hxi⟩
        exact hmin i hxi hi
  · rw [mem_iInter₂] at hx
    obtain ⟨i, his, hxi⟩ := hW s (Nat.lt_of_succ_lt hs) x
    obtain ⟨i', his', hxi'⟩ := hW (s.erase i) (by rw [Finset.card_erase_of_mem his]; omega) x
    rw [Finset.mem_erase] at his'
    obtain ⟨⟨j, hj⟩, hxj⟩ := mem_iUnion.1 ((hx i his).resolve_left hxi)
    obtain ⟨⟨j', hj'⟩, hxj'⟩ := mem_iUnion.1 ((hx i' his'.2).resolve_left hxi')
    exact his'.1 (by rw [← hj, ← hj', hCd' j j' x hxj hxj'])
