module

public import EmbShift.Pair

@[expose] public section

/-! Vandermonde products in characteristic two. -/

namespace EmbShift

open Polynomial Lagrange

variable {F : Type*} [Field F] [CharP F 2] {V : Type*} [LinearOrder V] (t : V → F)

/-- The value at `x` of the monic polynomial with roots `t a`, `a ∈ T`. -/
noncomputable def P (T : Finset V) (x : F) : F := (nodal T t).eval x

/-- The product of the differences between elements of `S` and `T`. -/
noncomputable def Rr (S T : Finset V) : F := ∏ a ∈ S, P t T (t a)

/-- The Vandermonde product. -/
noncomputable def Δ (S : Finset V) : F := ∏ a ∈ S, ∏ b ∈ S with b < a, (t a - t b)

omit [CharP F 2] [LinearOrder V] in
lemma P_eq (T : Finset V) (x : F) : P t T x = ∏ a ∈ T, (x - t a) := eval_nodal

omit [CharP F 2] [LinearOrder V] in
lemma P_root {T : Finset V} {a : V} (h : a ∈ T) : P t T (t a) = 0 := eval_nodal_at_node h

omit [CharP F 2] in
lemma P_insert {T : Finset V} {a : V} (h : a ∉ T) (x : F) :
    P t (insert a T) x = (x - t a) * P t T x := by
  rw [P_eq, P_eq, Finset.prod_insert h]

omit [LinearOrder V] in
lemma sub_symm' (x y : F) : x - y = y - x := by
  rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, add_comm]

omit [LinearOrder V] in
lemma Rr_symm (S T : Finset V) : Rr t S T = Rr t T S := by
  simp only [Rr, P_eq]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => sub_symm' _ _

omit [CharP F 2] in
lemma Rr_insert_left {S : Finset V} (T : Finset V) {x : V} (h : x ∉ S) :
    Rr t (insert x S) T = P t T (t x) * Rr t S T := Finset.prod_insert h

lemma Rr_insert_right (S : Finset V) {T : Finset V} {x : V} (h : x ∉ T) :
    Rr t S (insert x T) = P t S (t x) * Rr t S T := by
  rw [Rr_symm, Rr_insert_left t S h, Rr_symm t T S]

omit [CharP F 2] [LinearOrder V] in
lemma Rr_eq_zero {S T : Finset V} (h : ¬ Disjoint S T) : Rr t S T = 0 := by
  obtain ⟨a, h1, h2⟩ := Finset.not_disjoint_iff.1 h
  exact Finset.prod_eq_zero h1 (P_root t h2)

lemma Δ_insert {S : Finset V} {x : V} (h : x ∉ S) : Δ t (insert x S) = Δ t S * P t S (t x) := by
  have h1 : (insert x S).filter (· < x) = S.filter (· < x) := by
    rw [Finset.filter_insert, ite_eq_right (lt_irrefl x)]
  have h2 : ∀ a ∈ S, ∏ b ∈ insert x S with b < a, (t a - t b) =
      (if x < a then t a - t x else 1) * ∏ b ∈ S with b < a, (t a - t b) := by
    intro a ha
    rw [Finset.filter_insert]
    split_ifs with hxa
    · rw [Finset.prod_insert (by simp [h])]
    · rw [one_mul]
  rw [Δ, Finset.prod_insert h, h1, Finset.prod_congr rfl h2, Finset.prod_mul_distrib, ← Δ,
    ← mul_assoc, mul_comm (Δ t S)]
  congr 1
  rw [← Finset.prod_filter, P_eq, ← Finset.prod_filter_mul_prod_filter_not S (· < x)]
  congr 1
  refine Finset.prod_congr ?_ fun a _ => sub_symm' _ _
  ext a
  simp only [Finset.mem_filter, not_lt, and_congr_right_iff]
  intro ha
  exact ⟨le_of_lt, fun hle => lt_of_le_of_ne hle (by rintro rfl; exact h ha)⟩

omit [CharP F 2] in
@[simp] lemma Δ_empty : Δ t ∅ = 1 := by simp [Δ]

omit [CharP F 2] [LinearOrder V] in
lemma P_ne_zero (ht : Function.Injective t) {T : Finset V} {x : V} (h : x ∉ T) :
    P t T (t x) ≠ 0 := by
  rw [P_eq]
  refine Finset.prod_ne_zero_iff.2 fun a ha => sub_ne_zero.2 fun e => h (ht e ▸ ha)

lemma Δ_ne_zero (ht : Function.Injective t) (S : Finset V) : Δ t S ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S h ih => rw [Δ_insert t h]; exact mul_ne_zero ih (P_ne_zero t ht h)

lemma Δ_union {S T : Finset V} (h : Disjoint S T) :
    Δ t (S ∪ T) = Δ t S * Δ t T * Rr t S T := by
  induction S using Finset.induction_on with
  | empty => simp [Rr]
  | insert x S hx ih =>
    rw [Finset.disjoint_insert_left] at h
    have hx' : x ∉ S ∪ T := by simp [hx, h.1]
    have hP : P t (S ∪ T) (t x) = P t S (t x) * P t T (t x) := by
      rw [P_eq, P_eq, P_eq, Finset.prod_union h.2]
    rw [Finset.insert_union, Δ_insert t hx', ih h.2, Δ_insert t hx, Rr_insert_left t T hx, hP]
    ring

lemma Δ_erase {S : Finset V} {x : V} (h : x ∈ S) :
    Δ t S = Δ t (S.erase x) * P t (S.erase x) (t x) := by
  conv_lhs => rw [← Finset.insert_erase h]
  exact Δ_insert t (Finset.notMem_erase _ _)

/-- Vandermonde determinants with a repeated row. -/
lemma vand (ht : Function.Injective t) (S : Finset V) {i : ℕ} (hi : i + 1 < S.card) :
    ∑ v ∈ S, t v ^ i * Δ t (S.erase v) = 0 := by
  have h := coeff_eq_sum (s := S) (v := t) (ht.injOn) (P := (X : F[X]) ^ i)
    (by rw [degree_X_pow]; exact_mod_cast (by omega : i < S.card))
  rw [coeff_X_pow, ite_eq_right (by omega)] at h
  have h2 : ∑ v ∈ S, t v ^ i * Δ t (S.erase v) = Δ t S *
      ∑ v ∈ S, eval (t v) ((X : F[X]) ^ i) / ∏ j ∈ S.erase v, (t v - t j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← P_eq, Δ_erase t hv, eval_pow, eval_X]
    have := P_ne_zero t ht (Finset.notMem_erase v S)
    field_simp
  rw [h2, ← h, mul_zero]

/-- The Laplace expansion of a Vandermonde determinant along the even and the odd exponents. -/
lemma evenodd (ht : Function.Injective t) (C : Finset V) :
    ∑ S ∈ C.powersetCard (C.card / 2), Δ t S ^ 2 * Δ t (C \ S) ^ 2 * ∏ v ∈ S, t v = Δ t C := by
  induction C using Finset.induction_on with
  | empty => simp
  | insert c C hc ih =>
    classical
    rw [Finset.card_insert_of_notMem hc]
    set n := C.card with hn
    set k := (n + 1) / 2 with hk
    -- the two parts of the sum, as polynomials in the parameter of `c`
    let f1 : Finset V → F[X] := fun S =>
      Polynomial.C (Δ t S ^ 2 * Δ t (C \ S) ^ 2 * ∏ v ∈ S, t v) * (X * nodal S t ^ 2)
    let f2 : Finset V → F[X] := fun S =>
      Polynomial.C (Δ t S ^ 2 * Δ t (C \ S) ^ 2 * ∏ v ∈ S, t v) * nodal (C \ S) t ^ 2
    let G : F[X] := ∑ S ∈ C.powerset with S.card + 1 = k, f1 S + ∑ S ∈ C.powersetCard k, f2 S
    have hsub : ∀ S ∈ C.powersetCard k, S ⊆ C ∧ S.card = k := fun S hS =>
      Finset.mem_powersetCard.1 hS
    have hG : eval (t c) G = ∑ S ∈ (insert c C).powersetCard k,
        Δ t S ^ 2 * Δ t (insert c C \ S) ^ 2 * ∏ v ∈ S, t v := by
      have e : (insert c C).powersetCard k =
          C.powersetCard k ∪ (C.powerset.filter (fun S => S.card + 1 = k)).image (insert c) := by
        ext S
        simp only [Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_powerset]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hcS : c ∈ S
          · refine Or.inr ⟨S.erase c, ⟨?_, ?_⟩, Finset.insert_erase hcS⟩
            · rwa [← Finset.subset_insert_iff]
            · rw [Finset.card_erase_add_one hcS, h2]
          · exact Or.inl ⟨(Finset.subset_insert_iff_of_notMem hcS).1 h1, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨R, ⟨h1, h2⟩, rfl⟩)
          · exact ⟨h1.trans (Finset.subset_insert _ _), h2⟩
          · exact ⟨Finset.insert_subset_insert _ h1, by
              rw [Finset.card_insert_of_notMem (fun h => hc (h1 h)), h2]⟩
      rw [e, Finset.sum_union, Finset.sum_image, add_comm, eval_add, eval_finsetSum, eval_finsetSum]
      · congr 1
        · refine Finset.sum_congr rfl fun S hS => ?_
          have hS := Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1
          have hcS : c ∉ S := fun h => hc (hS h)
          rw [Δ_insert t hcS, Finset.prod_insert hcS, Finset.insert_sdiff_insert,
            Finset.sdiff_insert_of_notMem hc]
          simp only [f1, eval_mul, eval_C, eval_X, eval_pow, P]
          ring
        · refine Finset.sum_congr rfl fun S hS => ?_
          have hcS : c ∉ S := fun h => hc ((hsub S hS).1 h)
          rw [Finset.insert_sdiff_of_notMem _ hcS, Δ_insert t (by simp [hc])]
          simp only [f2, eval_mul, eval_C, eval_pow, P]
          ring
      · intro S hS T hT h
        have hS := Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1
        have hT := Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1
        have := congrArg (fun S => S.erase c) h
        simpa [Finset.erase_insert (fun h => hc (hS h)), Finset.erase_insert (fun h => hc (hT h))]
          using this
      · rw [Finset.disjoint_left]
        intro S hS h
        obtain ⟨R, -, rfl⟩ := Finset.mem_image.1 h
        exact hc ((hsub _ hS).1 (Finset.mem_insert_self _ _))
    have hroot : ∀ a ∈ C, eval (t a) G = 0 := by
      intro a ha
      rw [eval_add, eval_finsetSum, eval_finsetSum]
      have e1 : ∑ S ∈ C.powerset with S.card + 1 = k, eval (t a) (f1 S) =
          ∑ S ∈ (C.powerset.filter (fun S => S.card + 1 = k)).filter (a ∉ ·), eval (t a) (f1 S) := by
        symm
        refine Finset.sum_filter_of_ne fun S _ h haS => h ?_
        simp [f1, eval_nodal_at_node haS]
      have e2 : ∑ S ∈ C.powersetCard k, eval (t a) (f2 S) =
          ∑ S ∈ (C.powersetCard k).filter (a ∈ ·), eval (t a) (f2 S) := by
        symm
        refine Finset.sum_filter_of_ne fun S _ h => ?_
        by_contra haS
        refine h ?_
        simp [f2, eval_nodal_at_node (Finset.mem_sdiff.2 ⟨ha, haS⟩)]
      have e3 : ∑ S ∈ (C.powersetCard k).filter (a ∈ ·), eval (t a) (f2 S) =
          ∑ S ∈ (C.powerset.filter (fun S => S.card + 1 = k)).filter (a ∉ ·),
            eval (t a) (f1 S) := by
        refine Finset.sum_bij' (fun S _ => S.erase a) (fun S _ => insert a S) ?_ ?_ ?_ ?_ ?_
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powerset] at hS ⊢
          exact ⟨⟨(Finset.erase_subset _ _).trans hS.1.1, by
            rw [Finset.card_erase_add_one hS.2, hS.1.2]⟩, Finset.notMem_erase _ _⟩
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powerset] at hS ⊢
          exact ⟨⟨Finset.insert_subset ha hS.1.1, by
            rw [Finset.card_insert_of_notMem hS.2, hS.1.2]⟩, Finset.mem_insert_self _ _⟩
        · intro S hS; exact Finset.insert_erase (Finset.mem_filter.1 hS).2
        · intro S hS; exact Finset.erase_insert (Finset.mem_filter.1 hS).2
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS
          have h1 : C \ S.erase a = insert a (C \ S) := by
            ext v; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
            by_cases hv : v = a
            · subst hv; simp [ha]
            · simp [hv]
          simp only [f1, f2, eval_mul, eval_C, eval_X, eval_pow, h1]
          rw [Δ_insert t (x := a) (S := C \ S) (by simp [hS.2]), Δ_erase t hS.2,
            ← Finset.mul_prod_erase S t hS.2]
          simp only [P]
          ring
      rw [e1, e2, e3]
      exact CharTwo.add_self_eq_zero _
    have hdeg1 : ∀ S : Finset V, (X * nodal S t ^ 2).Monic ∧
        (X * nodal S t ^ 2).natDegree = 2 * S.card + 1 := by
      intro S
      have hm := (nodal_monic (s := S) (v := t)).pow 2
      refine ⟨monic_X.mul hm, ?_⟩
      rw [monic_X.natDegree_mul hm, natDegree_X, (nodal_monic).natDegree_pow, natDegree_nodal]
      omega
    have hdeg2 : ∀ S : Finset V, (nodal S t ^ 2).Monic ∧
        (nodal S t ^ 2).natDegree = 2 * S.card := by
      intro S
      exact ⟨(nodal_monic).pow 2, by rw [(nodal_monic).natDegree_pow, natDegree_nodal]⟩
    have hcard2 : ∀ S ∈ C.powersetCard k, (C \ S).card = n - k := fun S hS => by
      rw [Finset.card_sdiff_of_subset (hsub S hS).1, (hsub S hS).2]
    have hco : ∀ (a : F) (p : F[X]) (m : ℕ), p.Monic ∧ p.natDegree = m → m ≤ n →
        (Polynomial.C a * p).coeff n = if m = n then a else 0 := by
      rintro a p m ⟨h1, h2⟩ hm
      rw [coeff_C_mul]
      split_ifs with h
      · rw [← h, ← h2, h1.coeff_natDegree, mul_one]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    have hcoeff : G.coeff n = Δ t C := by
      rw [← ih, coeff_add, finsetSum_coeff, finsetSum_coeff]
      rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hkm : k = n / 2 := by omega
        rw [Finset.sum_eq_zero, zero_add, ← hkm]
        · refine Finset.sum_congr rfl fun S hS => ?_
          have h1 := hcard2 S hS
          rw [hco _ _ _ (hdeg2 _) (by omega), ite_eq_left (by omega)]
        · intro S hS
          have h2 := (Finset.mem_filter.1 hS).2
          rw [hco _ _ _ (hdeg1 _) (by omega), ite_eq_right (by omega)]
      · rw [Finset.sum_eq_zero (s := C.powersetCard k), add_zero]
        · refine Finset.sum_congr ?_ fun S hS => ?_
          · ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
            refine and_congr_right fun _ => ?_
            omega
          · have h2 := (Finset.mem_powersetCard.1 hS).2
            rw [hco _ _ _ (hdeg1 _) (by omega), ite_eq_left (by omega)]
        · intro S hS
          have h1 := hcard2 S hS
          rw [hco _ _ _ (hdeg2 _) (by omega), ite_eq_right (by omega)]
    have hdeg : G.natDegree ≤ n := by
      refine natDegree_add_le_of_degree_le (natDegree_sum_le_of_forall_le _ _ fun S hS => ?_)
        (natDegree_sum_le_of_forall_le _ _ fun S hS => ?_)
      · have h2 := (Finset.mem_filter.1 hS).2
        exact (natDegree_C_mul_le _ _).trans (by rw [(hdeg1 S).2]; omega)
      · have h1 := hcard2 S hS
        exact (natDegree_C_mul_le _ _).trans (by rw [(hdeg2 _).2]; omega)
    have hfin : G = Polynomial.C (Δ t C) * nodal C t := by
      refine eq_of_degree_sub_lt_of_eval_index_eq (s := C) (v := t) ht.injOn ?_ fun a ha => ?_
      · rw [degree_lt_iff_coeff_zero]
        intro m hm
        rw [coeff_sub, coeff_C_mul]
        rcases (hn ▸ hm : n ≤ m).eq_or_lt with h | h
        · rw [← h, hcoeff]
          have := (nodal_monic (s := C) (v := t)).coeff_natDegree
          rw [natDegree_nodal] at this
          rw [this, mul_one, sub_self]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega),
            coeff_eq_zero_of_natDegree_lt (by rw [natDegree_nodal]; omega), mul_zero, sub_zero]
      · rw [hroot a ha, eval_mul, eval_nodal_at_node ha, mul_zero]
    rw [← hG, hfin, eval_mul, eval_C, Δ_insert t hc, P]

end EmbShift
