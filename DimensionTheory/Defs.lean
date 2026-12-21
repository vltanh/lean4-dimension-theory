module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Topology.InductiveDimension.Functions
public import Mathlib.Topology.UnitInterval

/-! # The definitions of the library

* `HasCoveringDimensionLE X n`: the space `X` has covering dimension at most `n`, that is, every
  finite open cover of `X` can be shrunk to an open cover in which any `n + 2` members with distinct
  indices have empty intersection. E. Čech introduced the covering dimension with refinements in
  place of shrinkings; `hasCoveringDimensionLE_iff_exists_refinement` proves that the two
  definitions agree.
* `middleThirds n`: the open middle thirds of level `n` of the interval `[0, 1]`.
* `mengerCurve`: K. Menger's universal curve in `ℝ³`, now called the Menger sponge, by the condition
  that no two coordinates lie in open middle thirds of one level.
  `mem_mengerCurve_iff_exists_digits` proves that it consists of the points whose coordinates have
  ternary expansions with at most one digit `1` at every place, that is, of what is left of the cube
  when it is divided into `27` cubes, those with two or three middle digits (the cube in the middle
  and the six that share a face with it) are removed, and this is repeated in each cube that is
  left.

The other notions are Mathlib's, in particular the small inductive dimension
`smallInductiveDimension`.

The blocks between the marker comments are copied into the Challenges of `palomar/` by
`scripts/sync_challenge_defs.py`. This module imports exactly what the Challenges import.

## References

* E. Čech, *Příspěvek k teorii dimense*, Časopis Pěst. Mat. Fys. 62 (1933), 277-291.
* K. Menger, *Allgemeine Räume und Cartesische Räume, zweite Mitteilung*, Proc. Akad. Amsterdam 29
  (1926), 1125-1128.
-/

@[expose] public section

open Set

-- BEGIN SHARED DEFINITIONS: coveringDimension

/-- `X` has covering dimension at most `n`: every finite open cover `U` of `X` has an open shrinking
`V` that covers `X` and in which any more than `n + 1` members have empty intersection. -/
def HasCoveringDimensionLE (X : Type*) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ (k : ℕ) (U : Fin k → Set X), (∀ i, IsOpen (U i)) → ⋃ i, U i = univ →
    ∃ V : Fin k → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ U i) ∧ ⋃ i, V i = univ ∧
      ∀ s : Finset (Fin k), n + 1 < s.card → ⋂ i ∈ s, V i = ∅

-- END SHARED DEFINITIONS: coveringDimension

-- BEGIN SHARED DEFINITIONS: mengerCurve

/-- The open middle thirds of level `n`: the intervals `((3k+1)/3^(n+1), (3k+2)/3^(n+1))`,
`0 ≤ k < 3^n`. -/
noncomputable def middleThirds (n : ℕ) : Set ℝ :=
  ⋃ k : Fin (3 ^ n), Ioo ((3 * (k : ℕ) + 1 : ℝ) / 3 ^ (n + 1)) ((3 * (k : ℕ) + 2 : ℝ) / 3 ^ (n + 1))

/-- The Menger sponge: the points of the unit cube of `ℝ³` of which, at every level, at most one
coordinate lies in the open middle thirds of that level. -/
noncomputable def mengerCurve : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧
    ∀ n, ∀ i j, i ≠ j → x i ∈ middleThirds n → x j ∉ middleThirds n}

-- END SHARED DEFINITIONS: mengerCurve
