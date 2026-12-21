module

public import DimensionTheory.ZeroDimensional.Basic
public import Mathlib.Topology.MetricSpace.Perfect

/-! # Zero-dimensional spaces in the Cantor space

* `exists_isEmbedding_nat_bool`: a second countable zero-dimensional `T0` space embeds in the Cantor
  space `ℕ → Bool`. Given a sequence of clopen sets that is a base, a point is sent to the sequence
  that says in which of them it lies.
* `exists_isEmbedding_of_not_countable`: it embeds in every uncountable Polish space, because the
  Cantor space does.

The first theorem is due to W. Sierpiński (1921), for separable metric spaces (R. Engelking,
*Dimension Theory*, notes to Section 1.3). The proof is the one of Theorem 1.3.15 there. The second
theorem contains the universality of the space of irrational numbers.

## References

* W. Sierpiński, *Sur les ensembles connexes et non connexes*, Fund. Math. 2 (1921), 81-95.
* R. Engelking, *Dimension Theory*, North-Holland, 1978, Section 1.3.
-/

@[expose] public section

open Set Topology TopologicalSpace

variable (X : Type*) [TopologicalSpace X] [T0Space X] [SecondCountableTopology X]
  [ZeroDimensionalSpace X]

/-- A second countable zero-dimensional `T0` space embeds in the Cantor space. -/
theorem exists_isEmbedding_nat_bool : ∃ f : X → ℕ → Bool, IsEmbedding f := by
  obtain ⟨B, hBsub, hBc, hB⟩ := (isTopologicalBasis_isClopen (X := X)).exists_countable
  -- The members of the base, and the empty set, as a sequence.
  obtain ⟨U, hU⟩ := (hBc.insert ∅).exists_eq_range (insert_nonempty ∅ B)
  have hUc : ∀ n, IsClopen (U n) := fun n => by
    rcases (hU ▸ mem_range_self n : U n ∈ insert ∅ B) with h | h
    · exact h ▸ isClopen_empty
    · exact hBsub h
  have hcont : Continuous fun x n => (U n).boolIndicator x :=
    continuous_pi fun n => (continuous_boolIndicator_iff_isClopen (U n)).2 (hUc n)
  refine ⟨fun x n => (U n).boolIndicator x, IsInducing.isEmbedding (isInducing_iff_nhds.2 fun x =>
    le_antisymm hcont.continuousAt.le_comap fun N hN => ?_)⟩
  obtain ⟨V, hVB, hxV, hVN⟩ := hB.mem_nhds_iff.1 hN
  obtain ⟨n, rfl⟩ : V ∈ range U := hU ▸ mem_insert_of_mem ∅ hVB
  have hV : (fun g : ℕ → Bool => g n) ⁻¹' {true} ∈ 𝓝 fun n => (U n).boolIndicator x :=
    ((isOpen_discrete _).preimage (continuous_apply n)).mem_nhds ((mem_iff_boolIndicator _ _).1 hxV)
  exact ⟨_, hV, fun y hy => hVN ((mem_iff_boolIndicator _ _).2 hy)⟩

/-- A second countable zero-dimensional `T0` space embeds in every uncountable Polish space. -/
theorem exists_isEmbedding_of_not_countable {Y : Type*} [TopologicalSpace Y] [PolishSpace Y]
    [Uncountable Y] : ∃ f : X → Y, IsEmbedding f := by
  obtain ⟨f, hf⟩ := exists_isEmbedding_nat_bool X
  obtain ⟨g, -, hg, hgi⟩ := (isClosed_univ (X := Y)).exists_nat_bool_injection_of_not_countable
    (by rw [countable_univ_iff]; exact not_countable)
  exact ⟨g ∘ f, (hg.isClosedEmbedding hgi).isEmbedding.comp hf⟩
