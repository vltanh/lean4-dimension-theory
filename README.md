# DimensionTheory

[![Lean Action CI](https://github.com/vltanh/lean4-dimension-theory/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/vltanh/lean4-dimension-theory/actions/workflows/lean_action_ci.yml)

A Lean 4 library of classical dimension theory, on Mathlib alone:

- the covering dimension:
  - its definitions by shrinkings and by refinements;
  - the finite closed sum theorem;
  - its comparison with the small inductive dimension of a compact metric space;
- the dimension of the cube and of Euclidean space, from the Poincaré–Miranda theorem;
- embedding theorems for compact metric spaces of dimension at most `n`:
  - density of the embeddings in a space of dimension at least `2n + 1`;
  - Nöbeling's universal space in `ℝ^(2n+1)`;
- Menger's universal curve, the Menger sponge: its ternary digits, compactness, dimension and
  universality;
- the Cantor space as universal zero-dimensional space, and Urysohn's embedding of separable metric
  spaces in the Hilbert space `ℓ²`.

**Status.** Every result below is proved, and no theorem takes an unproved result as a hypothesis.
The library builds with no `sorry` and no axiom beyond Lean's standard [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice)
and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound); [`scripts/Audit.lean`](scripts/Audit.lean) checks this for every declaration and fails otherwise.

**Not formalized.**

- the embedding theorems for separable metric spaces that are not compact;
- the converse comparison: the small inductive dimension of a compact metric space is at most its
  covering dimension;
- the sum theorem for countably many closed subspaces, and the decomposition theorem;
- the large inductive dimension;
- the dimension of Nöbeling's space;
- Menger's and Sierpiński's universal spaces of other dimensions;
- the topological characterization of the sponge (Anderson 1958).

**Planned extensions.**

- the converse comparison for compact metric spaces, which follows from the embedding in Nöbeling's
  space once the dimension of that space is known (Engelking, after Theorem 1.11.5);
- separable metric spaces, by a compactification that keeps the dimension;
- the countable sum theorem in normal spaces.

## Results

Notation:

- `HasCoveringDimensionLE X n`: the topological space `X` has covering dimension at most `n`, that
  is, every finite open cover `U_1, …, U_k` of `X` has an open shrinking `V_i ⊆ U_i` that covers `X`
  and in which any `n + 2` members with distinct indices have empty intersection;
- `ind X` is Mathlib's `smallInductiveDimension X`, which is `⊥` for the empty space;
- `I` is the interval `[0, 1]`, Mathlib's `unitInterval`;
- [`mengerCurve`](DimensionTheory/Defs.lean#L62) is the Menger sponge, the points of `I³` of which, for every `n`, at most one
  coordinate lies in the open middle thirds of level `n`, the intervals
  `((3k + 1) / 3^(n+1), (3k + 2) / 3^(n+1))`;
- an embedding is a homeomorphism onto its image (Mathlib's `Topology.IsEmbedding`).

The column "Source" names the source of the statement. [Method](#method) says which proofs follow
their source and which do not.

### Covering dimension

| Theorem | Lean | Source |
| --- | --- | --- |
| A space has covering dimension at most `n` if and only if every finite open cover has a finite open refinement that covers the space and of which more than `n + 1` different members never have a common point | [`hasCoveringDimensionLE_iff_exists_refinement`](DimensionTheory/Covering/Refinement.lean#L36) | Čech 1933 (the definition); Engelking, Proposition 1.6.9 |
| A closed subspace of a space of covering dimension at most `n` has covering dimension at most `n` | [`HasCoveringDimensionLE.of_isClosed`](DimensionTheory/Covering/Inductive.lean#L58) | standard |
| A space that is the union of finitely many closed subspaces of covering dimension at most `n` has covering dimension at most `n` | [`HasCoveringDimensionLE.of_iUnion_isClosed`](DimensionTheory/Covering/Inductive.lean#L136) | Čech 1933, for countably many in a normal space |
| A compact metric space `X` with `ind X ≤ n` has covering dimension at most `n` | [`HasSmallInductiveDimensionLT.hasCoveringDimensionLE`](DimensionTheory/Covering/Inductive.lean#L171) | Menger 1924, Urysohn 1926; proof as in Menger 1929, pp. 428–430 |

### The cube and Euclidean space

| Theorem | Lean | Source |
| --- | --- | --- |
| If `f : I^ι → ℝ^ι` is continuous, `ι` finite, with `f_j ≤ 0` on the face `x_j = 0` and `f_j ≥ 0` on the face `x_j = 1` for every `j`, then `f` has a zero (Poincaré–Miranda) | [`exists_eq_zero_of_nonpos_of_nonneg`](DimensionTheory/Euclidean/PoincareMiranda.lean#L379) | Poincaré, Miranda |
| If every point of the grid `{0, …, m}^ι` has a label `0` or `1` for each `j`, which is `0` on the face `x_j = 0` and `1` on the face `x_j = m`, then in some cell of the grid every label takes both values | [`PoincareMiranda.exists_cell`](DimensionTheory/Euclidean/PoincareMiranda.lean#L294) | see [Method](#method) |
| The cube `Iⁿ` has covering dimension at most `m` if and only if `n ≤ m` | [`hasCoveringDimensionLE_cube_iff`](DimensionTheory/Euclidean/Dimension.lean#L160) | Lebesgue 1911, 1921; Brouwer 1913 |
| `ind ℝⁿ = n` | [`smallInductiveDimension_euclideanSpace`](DimensionTheory/Euclidean/Dimension.lean#L146) | Menger 1924; Urysohn 1925 |
| `ind Iⁿ = n` | [`smallInductiveDimension_cube`](DimensionTheory/Euclidean/Dimension.lean#L153) | the same |

### Embeddings in Euclidean space

`X` is a compact metric space of covering dimension at most `n`.

| Theorem | Lean | Source |
| --- | --- | --- |
| Let `E` be a real normed space of finite dimension at least `2n + 1`, and `L_0, L_1, …` affine subspaces of `E` of dimension at most `n`. The embeddings of `X` in `E` whose image meets no `L_i` are dense in the space `C(X, E)` with the uniform distance | [`HasCoveringDimensionLE.dense_isEmbedding_forall_notMem`](DimensionTheory/Embedding/Nobeling.lean#L166) | Hurewicz 1933; Engelking, Theorems 1.11.4 and 1.11.5 |
| For affine subspaces `L_0, L_1, …` of `ℝ^(2n+1)` of dimension at most `n`, `X` embeds in `ℝ^(2n+1)` with an image that meets no `L_i` | [`HasCoveringDimensionLE.exists_isEmbedding_forall_notMem`](DimensionTheory/Embedding/Nobeling.lean#L195) | Menger 1926, without the subspaces; Nöbeling 1931, for the planes on which `n + 1` coordinates have given rational values |
| `X` embeds in Nöbeling's space, the set of the points of `ℝ^(2n+1)` that have at most `n` rational coordinates | [`HasCoveringDimensionLE.exists_isEmbedding_ncard_rational_le`](DimensionTheory/Embedding/NobelingSpace.lean#L46) | Nöbeling 1931 |

### The Menger sponge

| Theorem | Lean | Source |
| --- | --- | --- |
| A point of `ℝ³` lies in the sponge if and only if its coordinates have ternary expansions with at most one digit `1` at every place | [`mem_mengerCurve_iff_exists_digits`](DimensionTheory/Sponge/Digits.lean#L150) | Menger 1926 (the construction) |
| The sponge is compact | [`isCompact_mengerCurve`](DimensionTheory/Sponge/Dimension.lean#L268) | Menger 1926 |
| `ind mengerCurve = 1` | [`smallInductiveDimension_mengerCurve`](DimensionTheory/Sponge/Dimension.lean#L263) | Menger 1926 |
| Every compact metric space of covering dimension at most `1` embeds in the sponge | [`HasCoveringDimensionLE.exists_isEmbedding_mengerCurve`](DimensionTheory/Embedding/MengerSponge.lean#L97) | Menger 1926 |
| A compact metric space has covering dimension at most `1` if and only if it embeds in the sponge | [`hasCoveringDimensionLE_one_iff_exists_isEmbedding_mengerCurve`](DimensionTheory/Sponge/Universal.lean#L23) | the two theorems above |

### Zero-dimensional spaces and the Hilbert space

A space is zero-dimensional here if it has a base of sets that are open and closed (Mathlib's
`ZeroDimensionalSpace`).

| Theorem | Lean | Source |
| --- | --- | --- |
| A zero-dimensional second countable `T₀` space embeds in the Cantor space `ℕ → Bool` | [`exists_isEmbedding_nat_bool`](DimensionTheory/ZeroDimensional/Cantor.lean#L32) | Sierpiński 1921; Engelking, Theorem 1.3.15 |
| It embeds in every uncountable Polish space | [`exists_isEmbedding_of_not_countable`](DimensionTheory/ZeroDimensional/Cantor.lean#L51) | the theorem above, and Mathlib's perfect set theorem |
| A set of real numbers whose complement is dense is zero-dimensional | [`Real.zeroDimensionalSpace_of_dense_compl`](DimensionTheory/ZeroDimensional/Basic.lean#L62) | standard |
| The Hilbert cube `I^ℕ` embeds in `ℓ²` | [`exists_isEmbedding_hilbertCube_l2`](DimensionTheory/Embedding/HilbertCube.lean#L46) | standard |
| Every separable metric space embeds in `ℓ²` | [`exists_isEmbedding_l2`](DimensionTheory/Embedding/HilbertCube.lean#L76) | Urysohn 1924 |

## Palomar

The headline theorems are packaged for the [Palomar registry](https://palomar-registry.org) as an
entry, which has not been submitted. An entry is a directory `palomar/<Entry>/`:

- `Challenge.lean` states the theorems, with `sorry` proofs and the definitions they need, importing
  only Mathlib;
- `Solution.lean` proves the same statements from the library;
- `comparator.json` configures Comparator, which checks that the Solution proves the Challenge;
- `formalization.yaml` is the metadata (sources, scope, differences from the sources).

| Entry | Theorems | Sources | Files |
| --- | --- | --- | --- |
| [`palomar/TopologicalDimension`](palomar/TopologicalDimension) | the definitions of the covering dimension, its finite sum theorem and its comparison with the small inductive dimension; the Poincaré–Miranda theorem; the dimension of the cube and of Euclidean space; the density of embeddings and Nöbeling's space; the Menger sponge: digits, compactness, dimension, universality; the embeddings in the Cantor space and in `ℓ²` | Engelking (1978), Menger (1926, 1929), Nöbeling (1931), Urysohn (1924) | [`Challenge.lean`](palomar/TopologicalDimension/Challenge.lean), [`Solution.lean`](palomar/TopologicalDimension/Solution.lean), [`comparator.json`](palomar/TopologicalDimension/comparator.json), [`formalization.yaml`](palomar/TopologicalDimension/formalization.yaml) |

The definitions in the Challenge are copies of marked blocks of [`DimensionTheory/Defs.lean`](DimensionTheory/Defs.lean), made by
[`scripts/sync_challenge_defs.py`](scripts/sync_challenge_defs.py).

## Method

The module docstrings describe each argument, name its source and record where it departs from that
source.

- **Covering dimension.** From a refinement one gets a shrinking by uniting the members that lie in
  one member of the cover (Engelking). For the finite sum theorem the cover is shrunk on one closed
  subspace after the other. The comparison with the small inductive dimension is Menger's: cover the
  space by finitely many small basic sets, make them disjoint, and shrink the cover, by induction,
  on the union of their frontiers.
- **The Poincaré–Miranda theorem.** For each cell of a grid, add up over its monotone edge paths the
  products of the jumps, mod 2, of the labels along the path. By a discrete Stokes formula the total
  over the grid is `1`, so all labels jump in some cell; compactness gives the zero.
- **The covering theorem for the cube.** Attach to each member of a fine cover a vertex of the cube
  on the faces that the member meets. A partition of unity with these vertices as values maps every
  face into itself, so by the Poincaré–Miranda theorem the map takes every value in the open cube.
  If at most `n` members had a common point, the values would lie in finitely many proper affine
  subspaces, which are null sets.
- **The dimension of Euclidean space.** The lower bound comes from the covering theorem and the
  comparison of the dimensions. For the upper bound, a point of a sphere has small neighborhoods
  whose frontiers are sections of the sphere by hyperplanes, spheres of one dimension less.
- **Embeddings.** The Baire category theorem in `C(X, E)`: the maps that identify only points at
  distance less than `ε`, and the maps that miss one subspace, form dense open sets. Density comes
  from a partition of unity with values in general position.
- **The sponge.** By Nöbeling's theorem the space embeds in `ℝ³` with no two coordinates rational at
  one point. An increasing function of one variable, applied to the three coordinates, carries the
  image into the sponge. For the dimension, the planes through the centers of middle thirds cut the
  sponge in zero-dimensional sets.

### Sources

The last column says how the proofs here depart from the source.

| Source | Read | Used for | Departures |
| --- | --- | --- | --- |
| Engelking (1978) | Sections 1.1 to 1.3, 1.6 to 1.8, 1.11 | Prop 1.6.9; Thms 1.3.15, 1.11.4, 1.11.5; the route of Thm 1.11.6; the history | compact spaces only in Thms 1.11.4 and 1.11.5; Prop 1.6.9 without normality; in Thm 1.11.6 the function of one variable is constructed from its values on a dense set, not as a limit of piecewise linear ones |
| Menger (1929) | pp. 428–430 | the covering theorem in the proof of Satz IV; the lower bound for the dimension of Euclidean space (Satz IV) | the sum theorem for the covering dimension in place of the one for the inductive dimension |
| Urysohn (1924) | the article | the embedding in `ℓ²` | the compactness of the Hilbert cube in place of his estimate for the inverse map |

Cited for a statement or its origin, with another argument here:

- Menger (1926), the universality of the sponge: he constructs systems of neighborhoods in the space
  and in the sponge that correspond to each other;
- Nöbeling (1931), the embedding theorem: he constructs a convergent sequence of maps;
- Čech (1933), the sum theorem: he proves it for countably many closed subspaces of a normal space;
- Lebesgue (1911, 1921), Brouwer (1913) and Hurewicz (1929), the covering theorem for the cube: the
  proof in Lebesgue (1911) has a gap, Brouwer's uses the degree of a map, and Hurewicz's a parity
  argument on decompositions of the cube into intervals.

Arguments not taken from a source: the finite sum theorem, the proof of the Poincaré–Miranda theorem
and its application to the covering theorem, the upper bound for the dimension of Euclidean space by
spheres, the upper bound for the dimension of the sponge, and its description by digits.

Not read, and cited after Engelking's notes: Menger (1924), Urysohn (1925, 1926), Lebesgue (1921),
Sierpiński (1921), Bothe (1963). Not read, and cited after Engelking's notes and the review in the
*Jahrbuch über die Fortschritte der Mathematik* (JFM 59.1267.04): Hurewicz (1933), the origin of the
proof of the embedding theorem by the Baire category theorem. Full references are in
[docs/REFERENCES.md](docs/REFERENCES.md).

## Literature

| Result | Origin | Later work |
| --- | --- | --- |
| The covering theorem for the cube | Lebesgue 1911, Brouwer 1913, Lebesgue 1921 | proofs by Sperner's lemma (1928) and by decompositions of the cube (Hurewicz 1929) |
| `ind ℝⁿ = n` | Menger 1924; Urysohn 1925, announced in 1922 | |
| Covering dimension | Čech 1933, after Lebesgue's covering theorem | the three classical dimensions agree on separable metric spaces (Engelking, Section 1.7) |
| The embedding theorem | stated by Menger 1926, who proved the case `n = 1`; Nöbeling 1931, Pontrjagin and Tolstowa 1931, Lefschetz 1931 | Hurewicz 1933: proof by the Baire category theorem |
| The universal curve | Menger 1926 | Bothe 1963: the analogues of higher dimension; Anderson 1958: a topological characterization, and homogeneity; Bestvina 1988: characterizations in higher dimension |

### Related formalizations

Searched on 2026-12-21:

- GitHub code search;
- the Mathlib source and its pull requests;
- the Palomar registry;
- the titles of the Archive of Formal Proofs;
- the HOL Light sources.

Third-party code was read as text; none of it was built or audited. The projects are in Lean unless
said otherwise. The dimension of Euclidean space and the embedding theorem in `ℝ^(2n+1)` are
formalized in several of them. No formalization of the universality of the Menger sponge, and none
of the embedding in Nöbeling's space, was found.

| Project | Overlap | Not seen there |
| --- | --- | --- |
| Mathlib | the small inductive dimension and zero-dimensional spaces; the embedding of separable metric spaces in the Hilbert cube, which is used here | the covering dimension; the dimension of `ℝⁿ` |
| [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), `PaperLib/Topology/Dimension` | the covering dimension by shrinkings and refinements; finite and locally finite closed sum theorems; the equality of the covering, small inductive and large inductive dimensions of separable metrizable spaces; the dimension of the cube and of `ℝⁿ`; the embedding theorem in `ℝ^(2n+1)` for separable metrizable spaces, with uniform approximation for compact ones | embeddings that avoid affine subspaces; Nöbeling's space; the Menger sponge |
| [DRMacIver/topology-by-example](https://github.com/DRMacIver/topology-by-example) | the covering dimension and its countable closed sum theorem in normal spaces; the lower bound for the cube; the embedding theorem in `ℝ^(2n+1)` for separable metrizable spaces, with density; the Menger curve: compact, connected, of covering dimension at most `1` | embeddings that avoid affine subspaces; the universality of the curve |
| [plby/lean-proofs](https://github.com/plby/lean-proofs), Erdős problem 909 | the countable closed sum theorem for the small inductive dimension; Nöbeling's space has small inductive dimension at most `n` | the dimension of the cube; embedding theorems |
| [bigdegenenergy/solves](https://github.com/bigdegenenergy/solves), `proofs/mo-13538.lean` | for compact metric spaces, the comparison of the two dimensions and a continuous injection in `ℝ^(2n+1)` | density; the Menger sponge |
| [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) | a definition of the covering dimension by refinements | theorems on the dimension of spaces |
| [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti) | a Poincaré–Miranda theorem on a product of two balls, from Brouwer's fixed point theorem; the Hausdorff dimension of the Menger sponge | the topological dimension of the sponge |
| [haraldschilly/math-convex-analysis](https://github.com/haraldschilly/math-convex-analysis) | the Poincaré–Miranda theorem on boxes | dimension theory |
| [HOL Light](https://github.com/jrh13/hol-light), `Multivariate/paths.ml` and `degree.ml` | the small inductive dimension of subsets of `ℝⁿ`: the dimension of `ℝⁿ`, sum and decomposition theorems, the dimension `n` of the set of the points with at most `n` rational coordinates (`DIMENSION_ATMOST_RATIONAL_COORDINATES`) | the covering dimension; embedding theorems |
| Mizar ([Pąk 2009](https://doi.org/10.2478/v10037-009-0027-5); only the abstract was read) | the small inductive dimension | |

## Shorter proofs

Shorter arguments than those of the sources are listed in
[docs/SHORTER_PROOFS.md](docs/SHORTER_PROOFS.md), each with its scope and its status.

## Using the library

Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1`, the module system. In a [`lakefile.toml`](lakefile.toml), with `<commit>`
replaced by the full hash of the commit to use:

```toml
[[require]]
name = "DimensionTheory"
git = "https://github.com/vltanh/lean4-dimension-theory"
rev = "<commit>"
```

Then `import DimensionTheory`, or one of its modules. Build with `lake build`; audit the axioms with
`lake env lean scripts/Audit.lean` (it fails if a declaration of the library depends on `sorry` or
on any axiom beyond [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound)).

| Directory | Contents |
| --- | --- |
| [`Defs.lean`](DimensionTheory/Defs.lean) | the covering dimension and the Menger sponge |
| [`Covering/`](DimensionTheory/Covering) | closed subspaces, the finite sum theorem, the comparison with the small inductive dimension; refinements |
| [`Euclidean/`](DimensionTheory/Euclidean) | the Poincaré–Miranda theorem, the covering theorem for the cube, the dimension of Euclidean space |
| [`Embedding/`](DimensionTheory/Embedding) | points in general position, the embedding theorem and Nöbeling's space, the embedding in the sponge, the Hilbert cube in `ℓ²` |
| [`Sponge/`](DimensionTheory/Sponge) | the sponge in ternary digits, its compactness, dimension and universality |
| [`ZeroDimensional/`](DimensionTheory/ZeroDimensional) | zero-dimensional subspaces, the Cantor space |
| [`palomar/`](palomar) | the Palomar entry |

## Credits

- Maintained by The-Anh Vu-Le.
- Written by Claude (Opus 5.5 and Opus 5.6, models `claude-opus-5-5` and `claude-opus-5-6`) in
  Claude Code.
- No person has reviewed the statements or the proofs; Lean has checked the proofs.

## Licence

Apache 2.0 ([`LICENSE`](LICENSE)).
