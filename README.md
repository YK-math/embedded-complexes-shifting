# Algebraic shifting of complexes embedded in a sphere

A Lean 4 formalization of an inclusion conjectured by Kalai and Sarkaria for the algebraic shifting of
simplicial complexes that embed topologically in a sphere, and of the Lefschetz property behind it.

## Result

Let `K` be a finite simplicial complex on `N` vertices whose geometric realization embeds topologically in
the sphere `S^(D-1)`. The embedding is not assumed to be piecewise linear or to extend to a triangulation
of the sphere, and `K` is not assumed to be pure.

- `EmbShift.symmetric_shifting`, `EmbShift.exterior_shifting`: in characteristic zero, the symmetric and
  the exterior algebraic shifting of `K` are contained in the complex `Δ(D, N)`. For `N ≥ D + 1` this is
  the shifting of the boundary complex of the cyclic `D`-polytope with `N` vertices.
- `EmbShift.lefschetz`: let `F` be the field of rational functions over `𝔽₂` in variables `t_v`, one for
  each vertex, let `θ_i = ∑ t_v^i x_v`, and let `A` be the quotient of the face ring of `K` over `F` by
  `θ_0, …, θ_(D-1)`. For `D/2 < s ≤ D`, multiplication by `θ_D^(2s-D)` maps `A_(D-s)` onto `A_s`.

Not formalized: the version for embeddings in triangulated `𝔽₂`-homology spheres; the version with several
colours and its consequences for balanced shifting (Conjectures 8.2, 8.6 and 8.7 of Kalai, Nevo and Novik);
and the known fact that `Δ(D, N)` is the shifting of a cyclic polytope.

## Method

Suppose the Lefschetz property fails in degree `s`. A linear form on `A_s` that vanishes on the image
gives a chain on the deleted join of `K`: its values on two disjoint faces are multiplied, together with a
Vandermonde determinant. This chain is a cycle. The top power of the van Kampen class of the deleted
join vanishes because `K` embeds in the sphere, and evaluating it on the cycle gives a sum of squares with
independent coefficients, so the linear form is zero. The shifting statements follow by specialization from
characteristic two to characteristic zero.

All topology that is needed is proved here from Mathlib, by an explicit subdivision argument.

## Relation to earlier work

- The conjecture is Conjecture 27 of G. Kalai, *Algebraic shifting* (2002), Conjecture 5.1.1 of E. Nevo's
  thesis ([arXiv:0709.3265](https://arxiv.org/abs/0709.3265)), and Conjecture 8.1 of G. Kalai, E. Nevo and
  I. Novik, *Bipartite rigidity* ([arXiv:1312.0209](https://arxiv.org/abs/1312.0209)).
- K. Adiprasito and J. Hakavuori, *From links to rings*
  ([arXiv:2612.37506v1](https://arxiv.org/abs/2612.37506v1)), obtained the middle case of the Lefschetz
  property (`2s = D + 1`) for generic parameters and its numerical consequences. That case is not new here. Their proof also
  passes from a linear form to a cycle in the deleted product and evaluates the van Kampen class on it.
- K. Adiprasito, *Combinatorial Lefschetz theorems beyond positivity*
  ([arXiv:1812.10454](https://arxiv.org/abs/1812.10454)), treats complexes contained in triangulated spheres
  and manifolds.
- *Algebraic shifting and embeddability across characteristics*, an unrefereed preprint made public in the
  GitHub repository [jiaruiz077-cloud/F06-math-](https://github.com/jiaruiz077-cloud/F06-math-) on
  26 December 2026 (UTC), some hours after this repository, claims the same inclusions under weaker
  hypotheses, the exterior case in characteristic two, and counterexamples for exterior shifting in every
  odd characteristic. It was not used here, and its proofs have not been checked.

A limited search in December 2026 found no earlier proof of the full statement for topological embeddings.
Priority is not claimed.

## Files

- `Challenge.lean`: the definitions and statements, for reading.
- `Solution.lean`: the same statements, proved from the development.
- `EmbShift/`: the full development, using only Mathlib. `EmbShift/Defs.lean` repeats the definitions of
  `Challenge.lean`.
- `comparator.json`, `formalization.yaml`: verification settings and metadata.

Vertices are numbered from `0`. The proofs use only the axioms `propext`, `Quot.sound`, and
`Classical.choice`.

## How this was produced

Author and maintainer: Yoshitsugu Kojima
([ORCID 0009-0001-7629-4055](https://orcid.org/0009-0001-7629-4055)).

The mathematical argument and an informal note were generated with the AI system Astra 6.3. Claude
Opus 5.6 (Anthropic) checked them, wrote the Lean code, in which deleted products are replaced by deleted
joins, and prepared this repository. No human expert has reviewed the work, and it has not been peer
reviewed.

## Licence

Apache-2.0. See `LICENSE`.
