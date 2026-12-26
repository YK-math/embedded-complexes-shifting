module

public import EmbShift.Sym
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! The main theorems. -/

namespace EmbShift

open MvPolynomial

lemma eval_injective {σ E : Type*} [Field E] [CharZero E] {x : σ → E}
    (hx : AlgebraicIndependent ℚ x) :
    Function.Injective (MvPolynomial.eval₂Hom (Int.castRingHom E) x) := by
  have h : (MvPolynomial.eval₂Hom (Int.castRingHom E) x) =
      (MvPolynomial.aeval (R := ℚ) x).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ)) := by
    ext i <;> simp
  rw [h]
  intro p q hpq
  exact MvPolynomial.map_injective _ (RingHom.injective_int (Int.castRingHom ℚ)) (hx hpq)

theorem symShift_subset_of_embedding {N D : ℕ} {K : PreAbstractSimplicialComplex (Fin N)}
    {f : realization K → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1}
    (hf : Topology.IsEmbedding f) {E : Type*} [Field E] [CharZero E]
    {a : Matrix (Fin N) (Fin N) E}
    (ha : AlgebraicIndependent ℚ fun p : Fin N × Fin N => a p.1 p.2) :
    symShift K a ⊆ cyc D N :=
  symShift_subset (Emb.of_sphere (K := K) f hf.continuous hf.injective) a (eval_injective ha)

theorem extShift_subset_of_embedding {N D : ℕ} {K : PreAbstractSimplicialComplex (Fin N)}
    {f : realization K → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1}
    (hf : Topology.IsEmbedding f) {E : Type*} [Field E] [CharZero E]
    {a : Matrix (Fin N) (Fin N) E}
    (ha : AlgebraicIndependent ℚ fun p : Fin N × Fin N => a p.1 p.2) :
    extShift K a ⊆ cyc D N :=
  extShift_subset (Emb.of_sphere (K := K) f hf.continuous hf.injective) a (eval_injective ha)

theorem lefschetz_of_embedding {V : Type*} [Fintype V] {D s : ℕ} {K : PreAbstractSimplicialComplex V}
    {e : realization K → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1}
    (he : Topology.IsEmbedding e) (hDs : D < 2 * s) (hs : s ≤ D)
    {f : MvPolynomial V (GenField V)} (hf : f.IsHomogeneous s) :
    ∃ g : MvPolynomial V (GenField V), g.IsHomogeneous (D - s) ∧
      f - theta V D ^ (2 * s - D) * g ∈
        srIdeal (GenField V) K ⊔ Ideal.span {h | ∃ i < D, h = theta V i} := by
  classical
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  set J := srIdeal (GenField V) K ⊔ Ideal.span {h | ∃ i < D, h = theta V i} with hJ
  let P : Submodule (GenField V) (MvPolynomial V (GenField V)) :=
    (homogeneousSubmodule V (GenField V) (D - s)).map
      (LinearMap.mulLeft (GenField V) (theta V D ^ (2 * s - D)))
  have key : f ∈ P ⊔ J.restrictScalars (GenField V) := by
    by_contra h
    obtain ⟨Φ, h1, h2⟩ := Submodule.exists_le_ker_of_notMem h
    refine h1 ?_
    have hP : ∀ x ∈ P, Φ x = 0 := fun x hx => h2 (Submodule.mem_sup_left hx)
    have hJ' : ∀ x ∈ J, Φ x = 0 := fun x hx => h2 (Submodule.mem_sup_right hx)
    refine lef_dual (gt V) TI_gt (K := IsFace K) (Fc_down K)
      (Emb.of_sphere (K := K) e he.continuous he.injective) hDs hs Φ ?_ ?_ ?_ f hf
    · intro m hm
      exact hJ' _ (Ideal.mem_sup_left (monomial_mem_sr K hm 1))
    · intro i hi g _
      exact hJ' _ (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)))
    · intro g hg
      exact hP _ ⟨g, hg, rfl⟩
  obtain ⟨_, ⟨g, hg, rfl⟩, r, hr, h⟩ := Submodule.mem_sup.1 key
  refine ⟨g, hg, ?_⟩
  rw [← h]
  simpa using hr

end EmbShift
