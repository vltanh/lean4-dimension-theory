module

public import DimensionTheory.Defs
public import Mathlib.Data.Set.Card

/-! # Covering dimension by refinements

* `HasCoveringDimensionLE.mono`: the bound on the covering dimension may be enlarged.
* `hasCoveringDimensionLE_iff_exists_refinement`: a space has covering dimension at most `n` if and
  only if every finite open cover has a finite open refinement of which more than `n + 1` different
  members never have a common point. This is the definition of E. Čech. From a refinement one gets a
  shrinking by uniting the members that lie in one member of the given cover (the argument of
  R. Engelking, *Dimension Theory*, Proposition 1.6.9).

## References

* E. Čech, *Příspěvek k teorii dimense*, Časopis Pěst. Mat. Fys. 62 (1933), 277-291.
* R. Engelking, *Dimension Theory*, North-Holland, 1978, Section 1.6.
-/

@[expose] public section

open Set

variable {X : Type*} [TopologicalSpace X] {m n : ℕ}

/-- A space of covering dimension at most `m` has covering dimension at most `n` for `m ≤ n`. -/
theorem HasCoveringDimensionLE.mono (hmn : m ≤ n) (h : HasCoveringDimensionLE X m) :
    HasCoveringDimensionLE X n := fun k U hU hc =>
  let ⟨V, hVo, hVU, hVc, hV⟩ := h k U hU hc
  ⟨V, hVo, hVU, hVc, fun s hs => hV s (lt_of_le_of_lt (Nat.succ_le_succ hmn) hs)⟩

/-- **Čech's definition of the covering dimension.** A space has covering dimension at most `n` if
and only if every finite open cover `𝒰` has a finite open refinement `𝒱` that covers the space and
of which any more than `n + 1` different members have empty intersection. -/
theorem hasCoveringDimensionLE_iff_exists_refinement :
    HasCoveringDimensionLE X n ↔
      ∀ 𝒰 : Set (Set X), 𝒰.Finite → (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
        ∃ 𝒱 : Set (Set X), 𝒱.Finite ∧ (∀ V ∈ 𝒱, IsOpen V) ∧ (∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U) ∧
          ⋃₀ 𝒱 = univ ∧ ∀ 𝒲 ⊆ 𝒱, n + 1 < 𝒲.ncard → ⋂₀ 𝒲 = ∅ := by
  refine ⟨fun h 𝒰 hf hU hc => ?_, fun h k U hU hc => ?_⟩
  · obtain ⟨k, u, -, rfl⟩ := hf.fin_param
    obtain ⟨V, hVo, hVU, hVc, hV⟩ := h k u (forall_mem_range.1 hU) (sUnion_range u ▸ hc)
    refine ⟨range V, finite_range V, forall_mem_range.2 hVo,
      forall_mem_range.2 fun i => ⟨u i, mem_range_self i, hVU i⟩, sUnion_range V ▸ hVc,
      fun 𝒲 hW hcard => eq_empty_of_forall_notMem fun x hx => ?_⟩
    -- one index for each member of `𝒲`
    obtain ⟨s, hs, hbij⟩ := exists_subset_bijOn (V ⁻¹' 𝒲) V
    rw [image_preimage_eq_of_subset hW] at hbij
    lift s to Finset (Fin k) using s.toFinite
    refine eq_empty_iff_forall_notMem.1 (hV s ?_) x (mem_iInter₂.2 fun i hi => hx _ (hs hi))
    rwa [← hbij.image_eq, hbij.injOn.ncard_image, ncard_coe_finset] at hcard
  · obtain ⟨𝒱, -, hVo, hVU, hVc, hV⟩ := h (range U) (finite_range U) (forall_mem_range.2 hU)
      (sUnion_range U ▸ hc)
    simp only [exists_range_iff] at hVU
    choose φ hφ using hVU
    -- the union of the members of the refinement that belong to one member of the cover
    refine ⟨fun i => ⋃ (V : Set X) (hV : V ∈ 𝒱) (_ : φ V hV = i), V, fun i => ?_, fun i => ?_,
      eq_univ_of_forall fun x => ?_, fun s hs => eq_empty_of_forall_notMem fun x hx => ?_⟩
    · exact isOpen_iUnion fun V => isOpen_iUnion fun hV => isOpen_iUnion fun _ => hVo V hV
    · refine iUnion_subset fun V => iUnion_subset fun hV => iUnion_subset ?_
      rintro rfl
      exact hφ V hV
    · obtain ⟨V, hV, hxV⟩ := mem_sUnion.1 (hVc.ge (mem_univ x))
      exact mem_iUnion.2 ⟨φ V hV, mem_iUnion₂.2 ⟨V, hV, mem_iUnion.2 ⟨rfl, hxV⟩⟩⟩
    · simp only [mem_iInter, mem_iUnion, exists_prop] at hx
      choose! W hWV hWφ hxW using hx
      have hinj : InjOn W s := fun i hi j hj hij => by
        rw [← hWφ i hi, ← hWφ j hj]
        congr 1
      refine eq_empty_iff_forall_notMem.1 (hV (W '' s) (image_subset_iff.2 hWV) ?_) x
        (forall_mem_image.2 hxW)
      rwa [hinj.ncard_image, ncard_coe_finset]
