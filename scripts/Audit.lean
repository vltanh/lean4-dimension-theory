module

public meta import Lean.Elab.Command
-- One `import all` line per module of the library and per Solution of `palomar/`, so that the
-- proofs are visible (the module system hides them from a plain `import`). Generate the lines with
--   { find DimensionTheory -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
-- No Challenge is imported: each holds a copy of definitions of the library.
import all DimensionTheory.Covering.Inductive
import all DimensionTheory.Covering.Refinement
import all DimensionTheory.Defs
import all DimensionTheory.Embedding.GeneralPosition
import all DimensionTheory.Embedding.HilbertCube
import all DimensionTheory.Embedding.MengerSponge
import all DimensionTheory.Embedding.Nobeling
import all DimensionTheory.Embedding.NobelingSpace
import all DimensionTheory.Embedding.TernaryInterpolation
import all DimensionTheory.Euclidean.Dimension
import all DimensionTheory.Euclidean.Lebesgue
import all DimensionTheory.Euclidean.PoincareMiranda
import all DimensionTheory.Sponge.Digits
import all DimensionTheory.Sponge.Dimension
import all DimensionTheory.Sponge.Universal
import all DimensionTheory.ZeroDimensional.Basic
import all DimensionTheory.ZeroDimensional.Cantor
import all TopologicalDimension.Solution

/-!
# Axiom audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

Checks every declaration of the library and of the Solutions in `palomar/`, including private and
auxiliary ones: the run fails if one depends on an axiom other than Lean's standard `propext`,
`Classical.choice` and `Quot.sound`. A `sorry` shows up as the axiom `sorryAx`, and fails the run
too (`allowSorry := false`); with `allowSorry := true`, for work in progress, the declarations that
depend on `sorryAx` are listed instead. (The Challenges in `palomar/`, whose theorems are stated
with `sorry`, are not imported.) Prints the axioms on which the theorems of the Solutions depend.
-/

open Lean Elab Command

namespace Audit

/-- Whether declarations may still depend on `sorryAx`. -/
meta def allowSorry : Bool := false

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The theorems of the Challenges in `palomar/`, as proved in the Solutions. -/
meta def solutionResults : List Name :=
  [``TopologicalDimensionChallenge.hasCoveringDimensionLE_iff_exists_refinement,
   ``TopologicalDimensionChallenge.hasCoveringDimensionLE_of_iUnion_isClosed,
   ``TopologicalDimensionChallenge.hasCoveringDimensionLE_of_hasSmallInductiveDimensionLT,
   ``TopologicalDimensionChallenge.exists_eq_zero_of_nonpos_of_nonneg,
   ``TopologicalDimensionChallenge.hasCoveringDimensionLE_cube_iff,
   ``TopologicalDimensionChallenge.smallInductiveDimension_euclideanSpace,
   ``TopologicalDimensionChallenge.dense_isEmbedding_forall_notMem,
   ``TopologicalDimensionChallenge.exists_isEmbedding_ncard_rational_le,
   ``TopologicalDimensionChallenge.mem_mengerCurve_iff_exists_digits,
   ``TopologicalDimensionChallenge.isCompact_mengerCurve,
   ``TopologicalDimensionChallenge.smallInductiveDimension_mengerCurve,
   ``TopologicalDimensionChallenge.hasCoveringDimensionLE_one_iff_exists_isEmbedding_mengerCurve,
   ``TopologicalDimensionChallenge.exists_isEmbedding_nat_bool,
   ``TopologicalDimensionChallenge.exists_isEmbedding_l2]

/-- Whether `m` is a module of the library or a Solution of `palomar/`. -/
meta def isLibraryModule (m : Name) : Bool :=
  [`DimensionTheory, `TopologicalDimension].any (·.isPrefixOf m)

/-- The constants declared in the library and in the Solutions. -/
meta def libraryConstants (env : Environment) : Array Name := Id.run do
  let mut s : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.push c
  return s

elab "#audit" : command => do
  let env ← getEnv
  let mut rows : Array String := #[]
  for n in solutionResults do
    let axs ← liftCoreM <| collectAxioms n
    rows := rows.push s!"{n}: {axs.toList}"
  logInfo ("\n".intercalate rows.toList)
  let library := libraryConstants env
  let mut bad : Array Name := #[]
  let mut sorries : Array Name := #[]
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    let other := axs.filter (!standardAxioms.contains ·)
    if other.isEmpty then continue
    if other.all (· == ``sorryAx) then
      unless c.isInternal do sorries := sorries.push c
    else
      bad := bad.push c
  let sorted := sorries.qsort (·.toString < ·.toString)
  logInfo (s!"Checked {library.size} declarations of the library and the Solutions.\n" ++
    s!"{sorted.size} public declarations depend on `sorryAx`:\n" ++
    "\n".intercalate (sorted.toList.map toString))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"
  if !allowSorry && !sorries.isEmpty then
    throwError m!"declarations depend on `sorryAx`: {sorted}"

end Audit

#audit
