# Shorter proofs

Arguments shorter than those of the sources. The status "in the library" says that the library uses
the argument. Full references are in [REFERENCES.md](REFERENCES.md).

| Result | Source | Shorter proof | Scope | Status |
| --- | --- | --- | --- | --- |
| The finite closed sum theorem, [`HasCoveringDimensionLE.of_iUnion_isClosed`](../DimensionTheory/Covering/Inductive.lean#L136) | Čech 1933 | shrink the cover on one closed subspace after the other: a shrinking of the traces on `F` extends to the space by adding the complement of `F` to each member, and later shrinkings keep what is achieved | finitely many closed subspaces, but any topological space; Čech has countably many, in a normal space | in the library |
| The embedding theorem, [`HasCoveringDimensionLE.exists_isEmbedding_forall_notMem`](../DimensionTheory/Embedding/Nobeling.lean#L194) | Nöbeling 1931 | the Baire category theorem (Hurewicz 1933): one approximation step, for one scale and one subspace, in place of a convergent sequence of maps with estimates that keep what the earlier steps achieved | compact metric spaces; it also gives the density of the embeddings | in the library |
| The universality of the sponge, [`HasCoveringDimensionLE.exists_isEmbedding_mengerCurve`](../DimensionTheory/Embedding/MengerSponge.lean#L97) | Menger 1926 | the embedding theorem for `n = 1`, avoiding the lines with two rational coordinates, and one increasing function applied to the three coordinates (the route of Bothe 1963), in place of corresponding systems of neighborhoods in the space and in the sponge | the same, given the embedding theorem | in the library |
| The embedding in `ℓ²`, [`exists_isEmbedding_l2`](../DimensionTheory/Embedding/HilbertCube.lean#L76) | Urysohn 1924 | the Hilbert cube is compact, so a continuous injection of it in `ℓ²` is an embedding, in place of the estimate for the inverse map | the same | in the library |
