module

public import EmbShift.Pair
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

@[expose] public section

/-! From a topological embedding of the geometric realization to a separating map on the cone. -/

namespace EmbShift

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The geometric realization of an abstract simplicial complex, in barycentric coordinates. -/
def Real' (K : PreAbstractSimplicialComplex V) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ (Finset.univ.filter fun v => x v ≠ 0) ∈ K.faces}

/-- The faces of `K`, together with the empty set. -/
def Fc (K : PreAbstractSimplicialComplex V) (S : Finset V) : Prop := S = ∅ ∨ S ∈ K.faces

omit [Fintype V] [LinearOrder V] in
lemma Fc_down (K : PreAbstractSimplicialComplex V) : ∀ S T, T ⊆ S → Fc K S → Fc K T := by
  intro S T hTS hS
  rcases T.eq_empty_or_nonempty with h | h
  · exact Or.inl h
  · rcases hS with rfl | hS
    · exact Or.inl (Finset.subset_empty.1 hTS)
    · exact Or.inr ((K.isRelLowerSet_faces hS).2 hTS h)

lemma Emb.of_sphere {K : PreAbstractSimplicialComplex V} {D : ℕ}
    (f : Real' K → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) (hc : Continuous f)
    (hi : Function.Injective f) : Emb (Fc K) D := by
  classical
  let g : (V → ℝ) → EuclideanSpace ℝ (Fin D) := fun x => if h : x ∈ Real' K then (f ⟨x, h⟩).1 else 0
  have hg : ∀ x (h : x ∈ Real' K), g x = (f ⟨x, h⟩).1 := fun x h => dite_eq_left h
  have hgc : ContinuousOn g (Real' K) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (Real' K).domRestrict g = fun x => (f x).1 := by
      funext x; exact hg _ x.2
    rw [this]; exact continuous_subtypeVal.comp hc
  let σ : (V → ℝ) → ℝ := fun x => ∑ v, x v
  have hσ : Continuous σ := by fun_prop
  let ψ : (V → ℝ) → EuclideanSpace ℝ (Fin D) := fun x => σ x • g ((σ x)⁻¹ • x)
  let U : Set (V → ℝ) := ⋃ S ∈ {S | Fc K S}, Cell S
  have hpos : ∀ S, ∀ x ∈ Cell (V := V) S, 0 ≤ σ x := fun S x hx =>
    Finset.sum_nonneg fun v _ => hx.1 v
  have hzero : ∀ S, ∀ x ∈ Cell (V := V) S, σ x = 0 → x = 0 := fun S x hx h => by
    funext v
    exact (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hx.1 v).1 h v (Finset.mem_univ v)
  have hmem : ∀ S, Fc K S → ∀ x ∈ Cell S, σ x ≠ 0 → (σ x)⁻¹ • x ∈ Real' K := by
    intro S hS x hx h
    refine ⟨fun v => mul_nonneg (inv_nonneg.2 (hpos S x hx)) (hx.1 v), ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ h
    · have h1 : (Finset.univ.filter fun v => ((σ x)⁻¹ • x) v ≠ 0) ⊆ S := by
        intro v hv
        by_contra hvS
        simp [hx.2 v hvS] at hv
      refine (Fc_down K _ _ h1 hS).resolve_left fun h2 => h ?_
      refine Finset.sum_eq_zero fun v _ => ?_
      by_contra hv
      have : v ∈ Finset.univ.filter fun v => ((σ x)⁻¹ • x) v ≠ 0 := by simp [h, hv]
      rw [h2] at this; simp at this
  have hU : ∀ x ∈ U, ∃ S, Fc K S ∧ x ∈ Cell S := fun x hx => by
    obtain ⟨S, hS, hx⟩ := Set.mem_iUnion₂.1 hx; exact ⟨S, hS, hx⟩
  have hn : ∀ S, Fc K S → ∀ x ∈ Cell S, ‖ψ x‖ = σ x := by
    intro S hS x hx
    by_cases h : σ x = 0
    · simp [ψ, h]
    · have h1 := (f ⟨_, hmem S hS x hx h⟩).2
      rw [mem_sphere_zero_iff_norm] at h1
      simp only [ψ]
      rw [norm_smul, hg _ (hmem S hS x hx h), h1, mul_one, Real.norm_of_nonneg (hpos S x hx)]
  have hψ : ContinuousOn ψ U := by
    intro x hxU
    obtain ⟨S, hS, hx⟩ := hU x hxU
    by_cases h : σ x = 0
    · have hx0 : ψ x = 0 := by simp [ψ, h]
      rw [ContinuousWithinAt, hx0]
      refine squeeze_zero_norm' (a := σ) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with y hy
        obtain ⟨T, hT, hy⟩ := hU y hy
        exact (hn T hT y hy).le
      · rw [← h]; exact hσ.continuousWithinAt
    · have hnear : ∀ᶠ y in nhdsWithin x U, σ y ≠ 0 :=
        (hσ.continuousWithinAt (s := U)).eventually_ne h
      have h1 : Filter.Tendsto (fun y => (σ y)⁻¹ • y) (nhdsWithin x U)
          (nhdsWithin ((σ x)⁻¹ • x) (Real' K)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact ((hσ.continuousWithinAt (s := U)).inv₀ h).smul continuousWithinAt_id
        · filter_upwards [self_mem_nhdsWithin, hnear] with y hy hy0
          obtain ⟨T, hT, hy⟩ := hU y hy
          exact hmem T hT y hy hy0
      exact (hσ.continuousWithinAt (s := U)).smul
        ((hgc _ (hmem S hS x hx h)).tendsto.comp h1)
  refine ⟨fun x => WithLp.ofLp (ψ x), ?_, ?_⟩
  · exact (PiLp.continuous_ofLp 2 _).comp_continuousOn hψ
  · intro S T hS hT hd x hx y hy hxy
    have hxy : ψ x = ψ y := WithLp.ofLp_injective 2 hxy
    have h1 : σ x = σ y := by rw [← hn S hS x hx, ← hn T hT y hy, hxy]
    by_cases h : σ x = 0
    · exact ⟨hzero S x hx h, hzero T y hy (h1 ▸ h)⟩
    · have h2 : σ y ≠ 0 := h1 ▸ h
      have h3 : g ((σ x)⁻¹ • x) = g ((σ y)⁻¹ • y) := by
        have : σ x • g ((σ x)⁻¹ • x) = σ x • g ((σ y)⁻¹ • y) := by
          conv_rhs => rw [h1]
          exact hxy
        exact smul_right_injective _ h this
      rw [hg _ (hmem S hS x hx h), hg _ (hmem T hT y hy h2)] at h3
      have h4 := congrArg Subtype.val (hi (Subtype.ext h3))
      simp only at h4
      rw [← h1] at h4
      have h5 : x = y := smul_right_injective _ (inv_ne_zero h) h4
      subst h5
      have : x = 0 := by
        funext v
        by_cases hv : v ∈ S
        · exact hy.2 v (Finset.disjoint_left.1 hd hv)
        · exact hx.2 v hv
      exact ⟨this, this⟩

end EmbShift
