module

public import EmbShift.Delta

@[expose] public section

/-! Contractions, and the quadratic form given by alternating pairs. -/

namespace EmbShift

open Polynomial Lagrange

variable {F : Type*} [Field F] [CharP F 2] {V : Type*} [Fintype V] [LinearOrder V] (t : V → F)

/-- Contraction of `w` with the linear form `b`. -/
def ctr (b : V → F) (w : Finset V → F) (R : Finset V) : F := ∑ v ∈ Rᶜ, b v * w (insert v R)

/-- `w` is annihilated by the contractions with `v ↦ t v ^ i`, `i < r`. -/
def IU (r : ℕ) (w : Finset V → F) : Prop := ∀ i < r, ctr (fun v => t v ^ i) w = 0

/-- `w` is supported on sets with `h` elements. -/
def Sp (h : ℕ) (w : Finset V → F) : Prop := ∀ S, S.card ≠ h → w S = 0

omit [CharP F 2] in
lemma ctr_add (b : V → F) (u w : Finset V → F) : ctr b (u + w) = ctr b u + ctr b w := by
  funext R; simp [ctr, mul_add, Finset.sum_add_distrib]

omit [CharP F 2] in
lemma ctr_smul (b : V → F) (c : F) (w : Finset V → F) : ctr b (c • w) = c • ctr b w := by
  funext R; simp [ctr, Finset.mul_sum, mul_left_comm]

omit [CharP F 2] in
lemma ctr_zero (b : V → F) : ctr b (0 : Finset V → F) = 0 := by
  funext R; simp [ctr]

omit [CharP F 2] in
lemma ctr_ctr (b c : V → F) (w : Finset V → F) (R : Finset V) :
    ctr b (ctr c w) R =
      ∑ p ∈ (Rᶜ ×ˢ Rᶜ).filter (fun p => p.1 ≠ p.2),
        b p.1 * c p.2 * w (insert p.1 (insert p.2 R)) := by
  rw [Finset.sum_filter, Finset.sum_product, ctr]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [ctr, Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun u _ => ?_
  · ext u; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_filter]; tauto
  · rw [Finset.insert_comm]; ring

omit [CharP F 2] in
lemma ctr_comm (b c : V → F) (w : Finset V → F) : ctr b (ctr c w) = ctr c (ctr b w) := by
  funext R
  rw [ctr_ctr, ctr_ctr]
  refine Finset.sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨hp.1.symm, hp.2.symm⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨hp.1.symm, hp.2.symm⟩
  · intro p _; rfl
  · intro p _; rfl
  · intro p _; simp only [Prod.fst_swap, Prod.snd_swap]; rw [Finset.insert_comm]; ring

lemma ctr_self (b : V → F) (w : Finset V → F) : ctr b (ctr b w) = 0 := by
  funext R
  rw [ctr_ctr]
  refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · intro p _
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [Finset.insert_comm, mul_comm (b p.2)]
    exact CharTwo.add_self_eq_zero _
  · intro p hp _ h
    exact (Finset.mem_filter.1 hp).2 (congrArg Prod.snd h)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨hp.1.symm, hp.2.symm⟩
  · intro p _; rfl

omit [CharP F 2] in
lemma ctr_Sp (b : V → F) {h : ℕ} {w : Finset V → F} (hw : Sp (h + 1) w) : Sp h (ctr b w) := by
  intro R hR
  refine Finset.sum_eq_zero fun v hv => ?_
  rw [hw _ (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hv)]; omega), mul_zero]

/-- Passing from `IU r` to `IU (r + 1)` by contraction. -/
lemma IU_ctr {r : ℕ} {w : Finset V → F} (hw : IU t r w) :
    IU t (r + 1) (ctr (fun v => t v ^ r) w) := by
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
  · rw [ctr_comm, hw i h, ctr_zero]
  · exact ctr_self _ _

omit [CharP F 2] in
/-- Contraction with a polynomial in the parameters. -/
lemma ctr_poly {r : ℕ} {w : Finset V → F} (hw : IU t r w) (p : F[X]) (hp : p.natDegree ≤ r)
    (R : Finset V) : ∑ v ∈ Rᶜ, p.eval (t v) * w (insert v R) =
      p.coeff r * ctr (fun v => t v ^ r) w R := by
  have h1 : ∀ v, p.eval (t v) = ∑ i ∈ Finset.range (r + 1), p.coeff i * t v ^ i := fun v =>
    eval_eq_sum_range' (by omega) _
  simp only [h1, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · rw [ctr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  · intro i hi
    have := congrFun (hw i (Finset.mem_range.1 hi)) R
    rw [ctr, Pi.zero_apply] at this
    simp only [mul_assoc, ← Finset.mul_sum, this, mul_zero]

omit [CharP F 2] in
lemma sum_P {r : ℕ} {w : Finset V → F} (hw : IU t r w) {T : Finset V} (hT : T.card = r)
    (R : Finset V) : ∑ v ∈ Rᶜ, P t T (t v) * w (insert v R) = ctr (fun v => t v ^ r) w R := by
  have h1 : (nodal T t).natDegree = r := by rw [natDegree_nodal, hT]
  have h2 := (nodal_monic (s := T) (v := t)).coeff_natDegree
  rw [h1] at h2
  simp only [P]
  rw [ctr_poly t hw _ h1.le, h2, one_mul]

omit [CharP F 2] in
lemma sum_P_lt {r : ℕ} {w : Finset V → F} (hw : IU t r w) {T : Finset V} (hT : T.card < r)
    (R : Finset V) : ∑ v ∈ Rᶜ, P t T (t v) * w (insert v R) = 0 := by
  have h1 : (nodal T t).natDegree = T.card := natDegree_nodal
  simp only [P]
  rw [ctr_poly t hw _ (by omega), coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

omit [CharP F 2] in
lemma IU_mono {r s : ℕ} (h : r ≤ s) {w : Finset V → F} (hw : IU t s w) : IU t r w :=
  fun i hi => hw i (by omega)

/-- The bilinear pairing given by alternating pairs. -/
noncomputable def Bil (u w : Finset V → F) : F := ∑ S, ∑ T, Rr t S T * u S * w T * A F S T

/-- Moving a vertex through the alternation cochain. -/
lemma A_move (f : Finset V → Finset V → F) (hf : ∀ S T, ¬ Disjoint S T → f S T = 0) :
    ∑ S, ∑ T, f S T * (A F S T + A F T S) =
      ∑ R, ∑ T, (∑ x ∈ Rᶜ, f (insert x R) T + ∑ x ∈ Tᶜ, f R (insert x T)) * A F R T := by
  have key := pair_adj f (fun S T => A F S T)
  simp only [smul_eq_mul] at key
  rw [← key]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
  by_cases h : Disjoint S T
  · rw [← A_cob h]
  · rw [hf S T h, zero_mul, zero_mul]

omit [CharP F 2] in
/-- The first half of `A_move` for products. -/
lemma move_left (u w : Finset V → F) (R T : Finset V) :
    ∑ x ∈ Rᶜ, Rr t (insert x R) T * u (insert x R) * w T =
      Rr t R T * w T * ∑ x ∈ Rᶜ, P t T (t x) * u (insert x R) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Rr_insert_left t T (Finset.mem_compl.1 hx)]; ring

lemma move_right (u w : Finset V → F) (R T : Finset V) :
    ∑ x ∈ Tᶜ, Rr t R (insert x T) * u R * w (insert x T) =
      Rr t R T * u R * ∑ x ∈ Tᶜ, P t R (t x) * w (insert x T) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Rr_insert_right t R (Finset.mem_compl.1 hx)]; ring

omit [CharP F 2] [Fintype V] in
lemma A_zero {S T : Finset V} (h : S.card < T.card ∨ T.card + 1 < S.card) {f : F}
    (hf : ¬ Disjoint S T → f = 0) : f * A F S T = 0 := by
  by_cases hd : Disjoint S T
  · by_contra h0
    have := A_card hd (right_ne_zero_of_mul h0)
    omega
  · rw [hf hd, zero_mul]

/-- If `w` has degree `h + 1`, then pairing `w` with `u` reduces to its contraction. -/
lemma Bil_succ {h : ℕ} {u w : Finset V → F} (hu : Sp h u) (hw : Sp (h + 1) w) (hw' : IU t h w) :
    Bil t w u = Bil t (ctr (fun v => t v ^ h) w) u := by
  have h1 : Bil t w u = ∑ S, ∑ T, Rr t S T * w S * u T * (A F S T + A F T S) := by
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
    by_cases hS : S.card = h + 1
    · by_cases hT : T.card = h
      · rw [mul_add, A_zero (S := T) (T := S) (Or.inl (by omega)), add_zero]
        intro hd; rw [Rr_eq_zero t (fun h => hd h.symm)]; ring
      · rw [hu T hT]; ring
    · rw [hw S hS]; ring
  rw [h1, A_move _ (fun S T hd => by rw [Rr_eq_zero t hd]; ring), Bil]
  refine Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun T _ => ?_
  rw [add_mul, move_left, move_right]
  have e2 : Rr t R T * w R * (∑ x ∈ Tᶜ, P t R (t x) * u (insert x T)) * A F R T = 0 := by
    by_cases hR : R.card = h + 1
    · by_cases hT : T.card + 1 = h
      · exact A_zero (Or.inr (by omega)) fun hd => by rw [Rr_eq_zero t hd]; ring
      · rw [Finset.sum_eq_zero]
        · ring
        · intro x hx
          rw [hu _ (by rwa [Finset.card_insert_of_notMem (Finset.mem_compl.1 hx)]), mul_zero]
    · rw [hw R hR]; ring
  rw [e2, add_zero]
  by_cases hT : T.card = h
  · rw [sum_P t hw' hT]; ring
  · rw [hu T hT]; ring

/-- The form `Bil` is symmetric. -/
lemma Bil_symm {h : ℕ} {u w : Finset V → F} (hu : Sp h u) (hw : Sp h w) (hu' : IU t h u)
    (hw' : IU t h w) : Bil t u w + Bil t w u = 0 := by
  have e0 : Bil t w u = ∑ S, ∑ T, Rr t S T * u S * w T * A F T S := by
    rw [Bil, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
    rw [Rr_symm t T S]; ring
  have h1 : Bil t u w + Bil t w u =
      ∑ S, ∑ T, Rr t S T * u S * w T * (A F S T + A F T S) := by
    rw [e0, Bil, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun T _ => by ring
  rw [h1, A_move _ (fun S T hd => by rw [Rr_eq_zero t hd]; ring)]
  rcases h with _ | h
  · -- degree zero
    refine Finset.sum_eq_zero fun R _ => Finset.sum_eq_zero fun T _ => ?_
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · ring
    · intro x _; rw [hw _ (by simp)]; ring
    · intro x _; rw [hu _ (by simp)]; ring
  · set w' := ctr (fun v => t v ^ (h + 1)) w with hw'd
    have hw's : Sp h w' := ctr_Sp _ hw
    have e : ∀ R T : Finset V, (∑ x ∈ Rᶜ, Rr t (insert x R) T * u (insert x R) * w T +
        ∑ x ∈ Tᶜ, Rr t R (insert x T) * u R * w (insert x T)) * A F R T =
        Rr t R T * u R * w' T * A F R T := by
      intro R T
      rw [add_mul, move_left, move_right]
      have e1 : Rr t R T * w T * (∑ x ∈ Rᶜ, P t T (t x) * u (insert x R)) * A F R T = 0 := by
        by_cases hT : T.card = h + 1
        · by_cases hR : R.card = h
          · exact A_zero (Or.inl (by omega)) fun hd => by rw [Rr_eq_zero t hd]; ring
          · rw [Finset.sum_eq_zero]
            · ring
            · intro x hx
              rw [hu _ (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hx)]; omega),
                mul_zero]
        · rw [hw T hT]; ring
      rw [e1, zero_add]
      by_cases hR : R.card = h + 1
      · rw [sum_P t hw' hR]
      · rw [hu R hR]; ring
    simp only [e]
    rw [← Bil, Bil_succ t hw's hu (IU_mono t (Nat.le_succ h) hu'), hu' h (Nat.lt_succ_self h)]
    simp [Bil]

omit [CharP F 2] in
/-- An element of `Λ ^ h U_h` that vanishes on all sets disjoint from an `h`-set `B` is zero. -/
lemma eq_zero_of_disjoint (ht : Function.Injective t) {h : ℕ} {w : Finset V → F}
    (hw' : IU t h w) {B : Finset V} (hB : B.card = h)
    (h0 : ∀ S, Disjoint S B → w S = 0) : w = 0 := by
  have key : ∀ n (S : Finset V), (S ∩ B).card = n → w S = 0 := by
    intro n
    induction n with
    | zero =>
      intro S hS
      exact h0 S (Finset.disjoint_iff_inter_eq_empty.2 (Finset.card_eq_zero.1 hS))
    | succ n ih =>
      intro S hS
      obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < (S ∩ B).card)
      have hvS := (Finset.mem_inter.1 hv).1
      have hvB := (Finset.mem_inter.1 hv).2
      have h1 := sum_P_lt t hw' (T := B.erase v)
        (by rw [Finset.card_erase_of_mem hvB, hB]
            have := Finset.card_pos.2 ⟨v, hvB⟩; omega) (S.erase v)
      rw [Finset.sum_eq_single v] at h1
      · rw [Finset.insert_erase hvS] at h1
        exact (mul_eq_zero.1 h1).resolve_left (P_ne_zero t ht (Finset.notMem_erase _ _))
      · intro x hx hxv
        by_cases hxB : x ∈ B
        · rw [P_root t (Finset.mem_erase.2 ⟨hxv, hxB⟩), zero_mul]
        · rw [ih, mul_zero]
          rw [Finset.insert_inter_of_notMem hxB, Finset.erase_inter, Finset.card_erase_of_mem hv,
            hS]
          rfl
      · intro h; simp at h
  funext S
  exact key _ S rfl

/-- The basis element of `Λ ^ h U_h` attached to `I`, for a fixed set `B`. -/
noncomputable def bas (B I : Finset V) (S : Finset V) : F :=
  if S ⊆ B ∪ I ∧ S.card = I.card then Δ t ((B ∪ I) \ S) / Δ t B else 0

lemma bas_IU (ht : Function.Injective t) {B I : Finset V} (h : Disjoint B I)
    (hc : B.card = I.card) : IU t B.card (bas t B I) := by
  intro i hi
  funext R
  by_cases hR : R ⊆ B ∪ I ∧ R.card + 1 = I.card
  · have hcard : ((B ∪ I) \ R).card = I.card + 1 := by
      rw [Finset.card_sdiff_of_subset hR.1, Finset.card_union_of_disjoint h]; omega
    have h1 := vand t ht ((B ∪ I) \ R) (i := i) (by omega)
    have h2 : ctr (fun v => t v ^ i) (bas t B I) R =
        (∑ v ∈ (B ∪ I) \ R, t v ^ i * Δ t (((B ∪ I) \ R).erase v)) / Δ t B := by
      rw [ctr, Finset.sum_div]
      symm
      refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
      · intro v hv; simpa using (Finset.mem_sdiff.1 hv).2
      · intro v hv
        have hv' : v ∉ B ∪ I := by
          have := Finset.mem_sdiff.1 hv
          simp only [Finset.mem_compl, Finset.mem_sdiff, not_and, not_not] at this
          exact fun h => this.1 (this.2 h)
        rw [bas, ite_eq_right, mul_zero]
        exact fun h => hv' (h.1 (Finset.mem_insert_self _ _))
      · intro v hv
        have hv := Finset.mem_sdiff.1 hv
        rw [bas, ite_eq_left, mul_div_assoc]
        · congr 3
          ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]; tauto
        · exact ⟨Finset.insert_subset hv.1 hR.1, by
            rw [Finset.card_insert_of_notMem hv.2, hR.2]⟩
    rw [h2, h1, zero_div]; rfl
  · refine Finset.sum_eq_zero fun v hv => ?_
    rw [bas, ite_eq_right, mul_zero]
    rintro ⟨h1, h2⟩
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hv)] at h2
    exact hR ⟨(Finset.subset_insert _ _).trans h1, h2⟩

/-- The quadratic form is a sum of squares. -/
noncomputable def Qs (u : Finset V → F) : F := ∑ S, Δ t S ^ 2 * u S ^ 2 * ∏ v ∈ S, t v

lemma Q_bas (ht : Function.Injective t) {B I : Finset V} (h : Disjoint B I)
    (hc : B.card = I.card) : Bil t (bas t B I) (bas t B I) = Qs t (bas t B I) := by
  have hC : (B ∪ I).card = 2 * I.card := by rw [Finset.card_union_of_disjoint h]; omega
  have hB := Δ_ne_zero t ht B
  have e1 : Bil t (bas t B I) (bas t B I) = Δ t (B ∪ I) / Δ t B ^ 2 := by
    have h1 : ∀ S : Finset V, ∑ T, Rr t S T * bas t B I S * bas t B I T * A F S T =
        if S ∈ (B ∪ I).powerset then
          Δ t (B ∪ I) / Δ t B ^ 2 * A F S ((B ∪ I) \ S) else 0 := by
      intro S
      by_cases hS : S ⊆ B ∪ I
      · rw [ite_eq_left (Finset.mem_powerset.2 hS)]
        by_cases hSc : S.card = I.card
        · have hTc : ((B ∪ I) \ S).card = I.card := by
            rw [Finset.card_sdiff_of_subset hS]; omega
          rw [Finset.sum_eq_single ((B ∪ I) \ S)]
          · rw [bas, bas, ite_eq_left ⟨hS, hSc⟩, ite_eq_left ⟨Finset.sdiff_subset, hTc⟩,
              Finset.sdiff_sdiff_eq_self hS]
            conv_rhs => rw [← Finset.union_sdiff_of_subset hS, Δ_union t Finset.disjoint_sdiff,
              Finset.union_sdiff_of_subset hS]
            field_simp
          · intro T _ hT
            by_cases hd : Disjoint S T
            · rw [show bas t B I T = 0 from ite_eq_right ?_]
              · ring
              · rintro ⟨h1, h2⟩
                refine hT (Finset.eq_of_subset_of_card_le ?_ (by omega))
                intro x hx
                exact Finset.mem_sdiff.2 ⟨h1 hx, Finset.disjoint_right.1 hd hx⟩
            · rw [Rr_eq_zero t hd]; ring
          · intro h; simp at h
        · rw [Finset.sum_eq_zero]
          · symm
            refine A_zero ?_ fun h => absurd Finset.disjoint_sdiff h
            have := Finset.card_le_card hS
            rw [Finset.card_sdiff_of_subset hS]; omega
          · intro T _
            rw [show bas t B I S = 0 from ite_eq_right fun h => hSc h.2]; ring
      · rw [ite_eq_right (fun h => hS (Finset.mem_powerset.1 h))]
        refine Finset.sum_eq_zero fun T _ => ?_
        rw [show bas t B I S = 0 from ite_eq_right fun h => hS h.1]; ring
    rw [Bil]
    simp only [h1]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, A_split, mul_one]
  have e2 : Qs t (bas t B I) = Δ t (B ∪ I) / Δ t B ^ 2 := by
    have h1 : ∀ S : Finset V, Δ t S ^ 2 * bas t B I S ^ 2 * ∏ v ∈ S, t v =
        if S ∈ (B ∪ I).powersetCard ((B ∪ I).card / 2) then
          Δ t S ^ 2 * Δ t ((B ∪ I) \ S) ^ 2 * (∏ v ∈ S, t v) / Δ t B ^ 2 else 0 := by
      intro S
      simp only [Finset.mem_powersetCard, hC, Nat.mul_div_cancel_left _ two_pos, bas]
      split_ifs
      · field_simp
      · ring
    rw [Qs]
    simp only [h1]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, evenodd t ht]
  rw [e1, e2]

omit [CharP F 2] in
lemma Bil_add_left (u v w : Finset V → F) : Bil t (u + v) w = Bil t u w + Bil t v w := by
  simp only [Bil, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => by ring

omit [CharP F 2] in
lemma Bil_add_right (u v w : Finset V → F) : Bil t w (u + v) = Bil t w u + Bil t w v := by
  simp only [Bil, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => by ring

/-- The value of the alternating form on the diagonal. -/
theorem aniso (ht : Function.Injective t) {h : ℕ} {u : Finset V → F} (hu : Sp h u)
    (hu' : IU t h u) : Bil t u u = Qs t u := by
  by_cases hV : ∃ B : Finset V, B.card = h
  swap
  · have : u = 0 := funext fun S => hu S fun h => hV ⟨S, h⟩
    subst this; simp [Bil, Qs]
  obtain ⟨B, hB⟩ := hV
  let 𝒥 := (Bᶜ).powersetCard h
  have hJ : ∀ I ∈ 𝒥, Disjoint B I ∧ I.card = h := fun I hI => by
    have := Finset.mem_powersetCard.1 hI
    exact ⟨Finset.disjoint_left.2 fun x hx hxI => Finset.mem_compl.1 (this.1 hxI) hx, this.2⟩
  -- the good elements form a set closed under sums and multiples
  let G : (Finset V → F) → Prop := fun u => Sp h u ∧ IU t h u ∧ Bil t u u = Qs t u
  have hG0 : G 0 := ⟨fun _ _ => rfl, fun i _ => ctr_zero _, by simp [Bil, Qs]⟩
  have hGadd : ∀ u w, G u → G w → G (u + w) := by
    rintro u w ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    refine ⟨fun S hS => by rw [Pi.add_apply, h1 S hS, k1 S hS, add_zero],
      fun i hi => by rw [ctr_add, h2 i hi, k2 i hi, add_zero], ?_⟩
    have e : Qs t (u + w) = Qs t u + Qs t w := by
      simp only [Qs, ← Finset.sum_add_distrib, Pi.add_apply]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [CharTwo.add_sq]; ring
    rw [Bil_add_left, Bil_add_right, Bil_add_right, e, ← h3, ← k3]
    linear_combination Bil_symm t h1 k1 h2 k2
  have hGb : ∀ I ∈ 𝒥, ∀ c : F, G (c • bas t B I) := by
    intro I hI c
    obtain ⟨h1, h2⟩ := hJ I hI
    refine ⟨fun S hS => ?_, fun i hi => ?_, ?_⟩
    · rw [Pi.smul_apply, bas, ite_eq_right (fun h => hS (by omega)), smul_zero]
    · rw [ctr_smul, bas_IU t ht h1 (by omega) i (by omega), smul_zero]
    · have q := Q_bas t ht h1 (by omega)
      have e1 : Bil t (c • bas t B I) (c • bas t B I) = c ^ 2 * Bil t (bas t B I) (bas t B I) := by
        simp only [Bil, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => by ring
      have e2 : Qs t (c • bas t B I) = c ^ 2 * Qs t (bas t B I) := by
        simp only [Qs, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun S _ => by ring
      rw [e1, e2, q]
  have hsum : G (∑ I ∈ 𝒥, u I • bas t B I) :=
    Finset.sum_induction _ G hGadd hG0 fun I hI => hGb I hI _
  have hdiff : u - ∑ I ∈ 𝒥, u I • bas t B I = 0 := by
    refine eq_zero_of_disjoint t ht (h := h) (B := B) ?_ hB ?_
    · intro i hi
      rw [sub_eq_add_neg, ← neg_one_smul F, ctr_add, ctr_smul, hu' i hi, hsum.2.1 i hi]
      simp
    · intro S hS
      by_cases hSc : S.card = h
      · have hSJ : S ∈ 𝒥 := Finset.mem_powersetCard.2
          ⟨fun x hx => Finset.mem_compl.2 (Finset.disjoint_left.1 hS hx), hSc⟩
        rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single_of_mem S hSJ]
        · have : (B ∪ S) \ S = B := by
            rw [Finset.union_sdiff_right]; exact Finset.sdiff_eq_self_of_disjoint hS.symm
          rw [Pi.smul_apply, bas, ite_eq_left ⟨Finset.subset_union_right, rfl⟩, this,
            div_self (Δ_ne_zero t ht B), smul_eq_mul, mul_one, sub_self]
        · intro I hI hIS
          rw [Pi.smul_apply, bas, ite_eq_right, smul_zero]
          rintro ⟨h1, h2⟩
          refine hIS (Finset.eq_of_subset_of_card_le (fun x hx => ?_) h2.symm.le).symm
          exact (Finset.mem_union.1 (h1 hx)).resolve_left (Finset.disjoint_left.1 hS hx)
      · rw [Pi.sub_apply, hu S hSc, hsum.1 S hSc, sub_zero]
  rw [sub_eq_zero.1 hdiff]
  exact hsum.2.2

end EmbShift
