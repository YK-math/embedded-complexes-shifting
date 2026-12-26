module

public import EmbShift.Base
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

/-! The strong Lefschetz isomorphism in the face ring, in dual form. -/

namespace EmbShift

open MvPolynomial

variable {F : Type*} [Field F] {V : Type*} [Fintype V] [LinearOrder V] (t : V → F)

/-- The linear form with coefficients `t v ^ i`. -/
noncomputable def yy (i : ℕ) : MvPolynomial V F := ∑ v, C (t v ^ i) * X v

/-- The square-free monomial of a set. -/
noncomputable def xS (S : Finset V) : MvPolynomial V F := ∏ v ∈ S, X v

omit [Fintype V] [LinearOrder V] in
lemma xS_hom (S : Finset V) : (xS (F := F) S).IsHomogeneous S.card := by
  have := IsHomogeneous.prod S (fun v => (X v : MvPolynomial V F)) (fun _ => 1)
    fun v _ => isHomogeneous_X F v
  rwa [Finset.sum_const, smul_eq_mul, mul_one] at this

omit [LinearOrder V] in
lemma yy_hom (i : ℕ) : (yy t i).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun v _ => by
    simpa using (isHomogeneous_C V (t v ^ i)).mul (isHomogeneous_X F v)

omit [LinearOrder V] in
lemma phi_poly (Φ : MvPolynomial V F →ₗ[F] F) {D : ℕ} {g : MvPolynomial V F}
    (hB : ∀ i < D, Φ (yy t i * g) = 0) (p : Polynomial F) (hp : p.natDegree ≤ D) :
    ∑ v, p.eval (t v) * Φ (X v * g) = p.coeff D * Φ (yy t D * g) := by
  have h0 : ∀ i, Φ (yy t i * g) = ∑ v, t v ^ i * Φ (X v * g) := by
    intro i
    rw [yy, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul]
  have h1 : ∀ v, p.eval (t v) = ∑ i ∈ Finset.range (D + 1), p.coeff i * t v ^ i := fun v =>
    Polynomial.eval_eq_sum_range' (by omega) _
  simp only [h1, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · rw [h0, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  · intro i hi
    have := hB i (Finset.mem_range.1 hi)
    rw [h0] at this
    simp only [mul_assoc, ← Finset.mul_sum, this, mul_zero]

omit [Fintype V] in
lemma xS_insert {S : Finset V} {v : V} (hv : v ∉ S) : xS (F := F) (insert v S) = X v * xS S :=
  Finset.prod_insert hv

omit [Fintype V] in
lemma xS_eq (S : Finset V) : ∃ m : V →₀ ℕ, m.support = S ∧ (∀ v ∈ S, m v = 1) ∧
    xS (F := F) S = monomial m 1 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp [xS]⟩
  | insert a S ha ih =>
    obtain ⟨m, h1, h2, h3⟩ := ih
    have hma : m a = 0 := by rw [← Finsupp.notMem_support_iff, h1]; exact ha
    refine ⟨Finsupp.single a 1 + m, ?_, ?_, ?_⟩
    · ext v
      by_cases hv : v = a
      · subst hv; simp
      · simp [hv, ← h1]
    · intro v hv
      by_cases hv' : v = a
      · subst hv'; simp [hma]
      · simp [Ne.symm hv', h2 v (Finset.mem_of_mem_insert_of_ne hv hv')]
    · rw [xS_insert ha, h3, X, monomial_mul_monomial, one_mul]

variable [CharP F 2]

/-- A linear functional on the face ring that kills the parameters and the multiples of a power of
the Lefschetz element vanishes. -/
theorem lef_dual (ht : TI t) {K : Finset V → Prop} (hK : ∀ S T, T ⊆ S → K S → K T) {D s : ℕ}
    (hE : Emb K D) (hDs : D < 2 * s) (hs : s ≤ D) (Φ : MvPolynomial V F →ₗ[F] F)
    (hA : ∀ m : V →₀ ℕ, ¬ K m.support → Φ (monomial m 1) = 0)
    (hB : ∀ i < D, ∀ g : MvPolynomial V F, g.IsHomogeneous (s - 1) → Φ (yy t i * g) = 0)
    (hC : ∀ g : MvPolynomial V F, g.IsHomogeneous (D - s) → Φ (yy t D ^ (2 * s - D) * g) = 0)
    (f : MvPolynomial V F) (hf : f.IsHomogeneous s) : Φ f = 0 := by
  let w : Finset V → F := fun S => if S.card = s then Δ t S * Φ (xS S) else 0
  have hwS : Sp s w := fun S hS => ite_eq_right hS
  have hwK : On K w := by
    intro S hS
    by_contra h
    obtain ⟨m, h1, _, h3⟩ := xS_eq (F := F) S
    refine hS ?_
    simp only [w]
    rw [h3, hA m (by rwa [h1]), mul_zero, ite_self]
  have key : ∀ (R : Finset V) (i : ℕ) (u : Finset V → F) (G : MvPolynomial V F),
      R.card + i ≤ D → (G * xS R).IsHomogeneous (s - 1) →
      (∀ v ∉ R, u (insert v R) = Δ t (insert v R) * Φ (G * xS (insert v R))) →
      ctr (fun v => t v ^ i) u R =
        if R.card + i = D then Δ t R * Φ (yy t D * (G * xS R)) else 0 := by
    intro R i u G hRi hG hu
    have hm : (Lagrange.nodal R t).Monic := Lagrange.nodal_monic
    have hd : (Lagrange.nodal R t * Polynomial.X ^ i).natDegree = R.card + i := by
      rw [hm.natDegree_mul (Polynomial.monic_X_pow i), Lagrange.natDegree_nodal,
        Polynomial.natDegree_X_pow]
    have h1 := phi_poly t Φ (g := G * xS R) (fun i hi => hB i hi _ hG)
      (Lagrange.nodal R t * Polynomial.X ^ i) (by rw [hd]; exact hRi)
    have h2 : ctr (fun v => t v ^ i) u R = Δ t R * ∑ v,
        (Lagrange.nodal R t * Polynomial.X ^ i).eval (t v) * Φ (X v * (G * xS R)) := by
      rw [ctr, Finset.mul_sum]
      refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
      · intro v hv
        have hv : v ∈ R := by simpa using hv
        have := P_root t hv
        rw [P] at this
        rw [Polynomial.eval_mul, this]; ring
      · intro v hv
        have hv := Finset.mem_compl.1 hv
        rw [hu v hv, Δ_insert t hv, xS_insert hv, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, P, show G * (X v * xS R) = X v * (G * xS R) by ring]
        ring
    rw [h2, h1]
    split_ifs with h
    · have : (Lagrange.nodal R t * Polynomial.X ^ i).coeff D = 1 := by
        rw [← h, ← hd]; exact hm.mul (Polynomial.monic_X_pow i)
      rw [this, one_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hd]; omega)]; ring
  have hwI : IU t (D - s + 1) w := by
    intro i hi
    funext R
    by_cases hR : R.card + 1 = s
    · rw [key R i w 1 (by omega) (by rw [one_mul, show s - 1 = R.card by omega]; exact xS_hom R)
        fun v hv => ?_, ite_eq_right (by omega)]
      · rfl
      · rw [one_mul]
        exact ite_eq_left (by rw [Finset.card_insert_of_notMem hv]; exact hR)
    · refine Finset.sum_eq_zero fun v hv => ?_
      rw [hwS _ (by rwa [Finset.card_insert_of_notMem (Finset.mem_compl.1 hv)]), mul_zero]
  have hit : ∀ k ≤ s, ∀ R : Finset V, R.card + k = s →
      itc t (D - s + 1) w k R = Δ t R * Φ (yy t D ^ k * xS R) := by
    intro k
    induction k with
    | zero => intro _ R hR; rw [itc, pow_zero, one_mul]; exact ite_eq_left hR
    | succ k ih =>
      intro hk R hR
      have hh : (yy t D ^ k * xS R).IsHomogeneous (s - 1) := by
        have := ((yy_hom t D).pow k).mul (xS_hom (F := F) R)
        rwa [show 1 * k + R.card = s - 1 by omega] at this
      rw [itc, key R _ _ (yy t D ^ k) (by omega) hh, ite_eq_left (by omega), pow_succ']
      · rw [mul_assoc]
      · intro v hv
        exact ih (by omega) _ (by rw [Finset.card_insert_of_notMem hv]; omega)
  have hw0 : w = 0 := by
    refine ext_main ht hK hE hDs hs hwK hwS hwI ?_
    funext R
    by_cases hR : R.card = D - s
    · rw [hit _ (by omega) R (by omega), hC _ (hR ▸ xS_hom R), mul_zero]; rfl
    · refine itc_Sp t hwS _ (by omega) R ?_
      omega
  have hmon : ∀ n, ∀ m : V →₀ ℕ, m.degree = s → s - m.support.card ≤ n →
      Φ (monomial m 1) = 0 := by
    intro n
    induction n with
    | zero =>
      intro m hm hn
      obtain ⟨m', h1, h2, h3⟩ := xS_eq (F := F) m.support
      have hle : ∀ v ∈ m.support, 1 ≤ m v := fun v hv => Nat.one_le_iff_ne_zero.2
        (Finsupp.mem_support_iff.1 hv)
      have hsum : ∑ v ∈ m.support, m v = s := hm
      have hge : m.support.card ≤ s := by
        rw [← hsum, Finset.card_eq_sum_ones]; exact Finset.sum_le_sum hle
      have h4 : ∀ v ∈ m.support, 1 = m v := (Finset.sum_eq_sum_iff_of_le hle).1 (by
        rw [← Finset.card_eq_sum_ones, hsum]; omega)
      have h5 : m' = m := by
        ext v
        by_cases hv : v ∈ m.support
        · rw [h2 v hv, h4 v hv]
        · rw [Finsupp.notMem_support_iff.1 hv, ← Finsupp.notMem_support_iff, h1]; exact hv
      have h6 : w m.support = 0 := by rw [hw0]; rfl
      simp only [w] at h6
      rw [ite_eq_left (by omega), h3, h5] at h6
      exact (mul_eq_zero.1 h6).resolve_left (Δ_ne_zero t ht.inj _)
    | succ n ih =>
      intro m hm hn
      by_cases hn' : s - m.support.card ≤ n
      · exact ih m hm hn'
      have hsum : ∑ v ∈ m.support, m v = s := hm
      obtain ⟨u, hu, hu2⟩ : ∃ u ∈ m.support, 2 ≤ m u := by
        by_contra h
        push Not at h
        have : ∑ v ∈ m.support, m v ≤ ∑ v ∈ m.support, 1 :=
          Finset.sum_le_sum fun v hv => by have := h v hv; omega
        rw [hsum, ← Finset.card_eq_sum_ones] at this
        omega
      have hle : Finsupp.single u 1 ≤ m := by
        rw [Finsupp.single_le_iff]; omega
      obtain ⟨m', rfl⟩ := exists_add_of_le hle
      have hu1 : 1 ≤ m' u := by simp at hu2; omega
      have hsupp : (Finsupp.single u 1 + m').support = m'.support := by
        ext v
        by_cases hv : v = u
        · subst hv; simp; omega
        · simp [Ne.symm hv]
      have hdeg : m'.degree = s - 1 := by
        rw [map_add, Finsupp.degree_single] at hm; omega
      have hh : (monomial m' (1 : F)).IsHomogeneous (s - 1) := isHomogeneous_monomial _ hdeg
      rw [hsupp] at hn hn' hu
      have hcu := Finset.card_pos.2 ⟨u, hu⟩
      have hd : (Lagrange.nodal (m'.support.erase u) t).natDegree = m'.support.card - 1 := by
        rw [Lagrange.natDegree_nodal, Finset.card_erase_of_mem hu]
      have h1 := phi_poly t Φ (g := monomial m' (1 : F)) (fun i hi => hB i hi _ hh)
        (Lagrange.nodal (m'.support.erase u) t) (by omega)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul,
        Finset.sum_eq_single u] at h1
      · rw [X, monomial_mul_monomial, one_mul] at h1
        exact (mul_eq_zero.1 h1).resolve_left (P_ne_zero t ht.inj (Finset.notMem_erase _ _))
      · intro v _ hv
        by_cases hvm : v ∈ m'.support
        · have := P_root t (Finset.mem_erase.2 ⟨hv, hvm⟩)
          rw [P] at this
          rw [this, zero_mul]
        · rw [X, monomial_mul_monomial, one_mul, ih, mul_zero]
          · rw [map_add, Finsupp.degree_single]; omega
          · have : (Finsupp.single v 1 + m').support = insert v m'.support := by
              ext x
              by_cases hx : x = v
              · subst hx; simp
              · simp [hx]
            rw [this, Finset.card_insert_of_notMem hvm]; omega
      · intro h; simp at h
  rw [f.as_sum, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have h1 : monomial m (f.coeff m) = f.coeff m • monomial m (1 : F) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have h2 := hf (mem_support_iff.1 hm)
  rw [h1, map_smul, hmon s m (by rw [← h2, Finsupp.degree_eq_weight_one]; rfl) (by omega),
    smul_zero]

end EmbShift
