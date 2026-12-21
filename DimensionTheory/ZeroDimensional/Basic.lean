module

public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.DenselyOrdered

/-! # Zero-dimensional subspaces

* `zeroDimensionalSpace_of_forall_exists_frontier_disjoint`: a set `S` is zero-dimensional as a
  subspace when every point of `S` has arbitrarily small open neighborhoods in the whole space
  whose frontiers miss `S`.
* `TopologicalSpace.IsTopologicalBasis.zeroDimensionalSpace_subtype`: in particular when the
  frontiers of the members of a base miss `S`.
* `Real.zeroDimensionalSpace_of_dense_compl`: a set of real numbers with dense complement is
  zero-dimensional.

For separable metric spaces the first two are one direction of Propositions 1.2.12 and 1.2.13 in
R. Engelking, *Dimension Theory*, North-Holland, 1978.
-/

@[expose] public section

open Set Topology TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- An open set whose frontier misses `S` has a clopen trace on the subspace `S`. -/
theorem IsOpen.isClopen_preimage_val_of_disjoint_frontier {S V : Set X} (hV : IsOpen V)
    (h : Disjoint (frontier V) S) : IsClopen ((↑) ⁻¹' V : Set S) := by
  refine ⟨?_, hV.preimage continuous_subtypeVal⟩
  have : ((↑) ⁻¹' V : Set S) = (↑) ⁻¹' closure V := by
    refine Subset.antisymm (preimage_mono subset_closure) fun x hx => ?_
    by_contra hxV
    exact disjoint_left.1 h (hV.frontier_eq ▸ ⟨hx, hxV⟩) x.property
  rw [this]
  exact isClosed_closure.preimage continuous_subtypeVal

/-- A set `S` is zero-dimensional as a subspace when every point of `S` has arbitrarily small open
neighborhoods in the whole space whose frontiers miss `S`. -/
theorem zeroDimensionalSpace_of_forall_exists_frontier_disjoint {S : Set X}
    (h : ∀ x ∈ S, ∀ U ∈ 𝓝 x, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ Disjoint (frontier V) S) :
    ZeroDimensionalSpace S := by
  rw [zeroDimensionalSpace_iff_nhds_hasBasis_isClopen]
  refine fun x => ⟨fun N => ⟨fun hN => ?_, fun ⟨W, ⟨hW, hxW⟩, hWN⟩ =>
    Filter.mem_of_superset (hW.isOpen.mem_nhds hxW) hWN⟩⟩
  obtain ⟨U, hU, hUN⟩ := (mem_nhds_subtype S x N).1 hN
  obtain ⟨V, hVo, hxV, hVU, hd⟩ := h x x.property U hU
  exact ⟨_, ⟨hVo.isClopen_preimage_val_of_disjoint_frontier hd, hxV⟩,
    (preimage_mono hVU).trans hUN⟩

/-- A set that misses the frontiers of the members of a base of the space is zero-dimensional as a
subspace. -/
theorem TopologicalSpace.IsTopologicalBasis.zeroDimensionalSpace_subtype {B : Set (Set X)}
    (hB : IsTopologicalBasis B) {S : Set X} (h : ∀ U ∈ B, Disjoint (frontier U) S) :
    ZeroDimensionalSpace S :=
  zeroDimensionalSpace_of_forall_exists_frontier_disjoint fun _ _ _ hU =>
    let ⟨V, hV, hxV, hVU⟩ := hB.mem_nhds_iff.1 hU
    ⟨V, hB.isOpen hV, hxV, hVU, h V hV⟩

/-- A set of real numbers with dense complement is zero-dimensional: the intervals with end points
in the complement form a base. -/
theorem Real.zeroDimensionalSpace_of_dense_compl {S : Set ℝ} (hS : Dense Sᶜ) :
    ZeroDimensionalSpace S := by
  refine zeroDimensionalSpace_of_forall_exists_frontier_disjoint fun x _ U hU => ?_
  obtain ⟨u, v, ⟨hux, hxv⟩, huv⟩ := mem_nhds_iff_exists_Ioo_subset.1 hU
  obtain ⟨a, haS, hua, hax⟩ := hS.exists_between hux
  obtain ⟨b, hbS, hxb, hbv⟩ := hS.exists_between hxv
  refine ⟨Ioo a b, isOpen_Ioo, ⟨hax, hxb⟩, (Ioo_subset_Ioo hua.le hbv.le).trans huv, ?_⟩
  rw [frontier_Ioo (hax.trans hxb), disjoint_left]
  rintro y (rfl | rfl)
  exacts [haS, hbS]
