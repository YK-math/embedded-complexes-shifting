module

public import Mathlib
public import EmbShift

public section

/-!
# Proofs of the statements in `Challenge.lean`

The definitions and the full development are in `EmbShift`.
-/

namespace EmbShift

open MvPolynomial

theorem symmetric_shifting {N D : ℕ} {K : PreAbstractSimplicialComplex (Fin N)}
    {f : realization K → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1}
    (hf : Topology.IsEmbedding f) {E : Type*} [Field E] [CharZero E]
    {a : Matrix (Fin N) (Fin N) E}
    (ha : AlgebraicIndependent ℚ fun p : Fin N × Fin N => a p.1 p.2) :
    symShift K a ⊆ cyc D N := by
  exact symShift_subset_of_embedding hf ha

theorem exterior_shifting {N D : ℕ} {K : PreAbstractSimplicialComplex (Fin N)}
    {f : realization K → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1}
    (hf : Topology.IsEmbedding f) {E : Type*} [Field E] [CharZero E]
    {a : Matrix (Fin N) (Fin N) E}
    (ha : AlgebraicIndependent ℚ fun p : Fin N × Fin N => a p.1 p.2) :
    extShift K a ⊆ cyc D N := by
  exact extShift_subset_of_embedding hf ha

theorem lefschetz {V : Type*} [Fintype V] {D s : ℕ} {K : PreAbstractSimplicialComplex V}
    {e : realization K → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1}
    (he : Topology.IsEmbedding e) (hDs : D < 2 * s) (hs : s ≤ D)
    {f : MvPolynomial V (GenField V)} (hf : f.IsHomogeneous s) :
    ∃ g : MvPolynomial V (GenField V), g.IsHomogeneous (D - s) ∧
      f - theta V D ^ (2 * s - D) * g ∈
        srIdeal (GenField V) K ⊔ Ideal.span {h | ∃ i < D, h = theta V i} := by
  exact lefschetz_of_embedding he hDs hs hf

end EmbShift
