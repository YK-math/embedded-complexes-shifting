module

public import EmbShift.Core
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section

/-! Cones, and the propagation of vanishing from the middle to all degrees. -/

namespace EmbShift

open Polynomial

section Propag
variable {F : Type*} [Field F] [CharP F 2] {V : Type*} [Fintype V] [LinearOrder V]
  {t : V → F} {K : Finset V → Prop} {D : ℕ}

/-- The vanishing statement in degree `j`. -/
def Pz (t : V → F) (K : Finset V → Prop) (D j : ℕ) : Prop :=
  ∀ u : Finset V → F, On K u → Sp j u → IU t (D - j + 2) u → u = 0

omit [CharP F 2] in
lemma eq_zero_of_all (ht : Function.Injective t) {j : ℕ} {u : Finset V → F}
    (hu : Sp (j + 1) u) (h : ∀ r, IU t r u) : u = 0 := by
  funext S
  by_cases hS : S.card = j + 1
  · obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
    have h1 := sum_P_lt t (h _) (Nat.lt_succ_self (Finset.univ.erase v).card) (S.erase v)
    rw [Finset.sum_eq_single v] at h1
    · rw [Finset.insert_erase hv] at h1
      exact (mul_eq_zero.1 h1).resolve_left (P_ne_zero t ht (Finset.notMem_erase _ _))
    · intro x _ hx
      rw [P_root t (Finset.mem_erase.2 ⟨hx, Finset.mem_univ _⟩), zero_mul]
    · intro h; simp at h
  · exact hu S hS

lemma Pz_succ (ht : Function.Injective t) (hK : ∀ S T, T ⊆ S → K S → K T) {j : ℕ} (hj : j < D)
    (h : Pz t K D j) : Pz t K D (j + 1) := by
  intro u hu hs hi
  refine eq_zero_of_all ht hs fun r => ?_
  induction r with
  | zero => intro i hi; omega
  | succ r ih =>
    by_cases hr : r < D - j + 1
    · exact IU_mono t (by omega) hi
    · intro i hi'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h1 | rfl
      · exact ih i h1
      · exact h _ (ctr_On hK _ hu) (ctr_Sp _ hs) (IU_mono t (by omega) (IU_ctr t ih))

lemma Pz_le (ht : Function.Injective t) (hK : ∀ S T, T ⊆ S → K S → K T) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ D) (h : Pz t K D i) : Pz t K D j := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact Pz_succ ht hK (by omega) (ih (by omega))

lemma Pz_odd (ht : TI t) (hK : ∀ S T, T ⊆ S → K S → K T) (hE : Emb K D) (hD : Odd D) {j : ℕ}
    (hj : D + 1 ≤ 2 * j) (hj' : j ≤ D) : Pz t K D j := by
  obtain ⟨k, hk⟩ := hD
  refine Pz_le ht.inj hK (i := k + 1) (by omega) hj' ?_
  intro u hu hs hi
  have h0 : cmp t D (k + 1) u (D - (k + 1)) = 0 := by
    rw [show D - (k + 1) = k by omega, ← cmp_ctr t (by omega) (Nat.lt_succ_self k), cmp,
      ite_eq_left le_rfl, Nat.sub_self, itc]
    exact hi _ (by omega)
  have := core ht hK hE (s := k + 1) (by omega) (by omega) hu hs (IU_mono t (by omega) hi) h0
  rwa [show (D + 1) / 2 = k + 1 by omega, cmp, ite_eq_left le_rfl, Nat.sub_self, itc] at this

/-- From the middle to the top. -/
lemma top_of_Pz (hK : ∀ S T, T ⊆ S → K S → K T) {s : ℕ} (hs : s ≤ D) {w : Finset V → F}
    (hwK : On K w) (hw : Sp s w) (hw' : IU t (D - s + 1) w) {h : ℕ} (hh : h ≤ s)
    (hP : ∀ j, h < j → j ≤ s → Pz t K D j) (h0 : cmp t D s w h = 0) : w = 0 := by
  have : ∀ j, h ≤ j → j ≤ s → cmp t D s w j = 0 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => h0
    | succ j hj ih =>
      intro hjs
      refine hP (j + 1) (by omega) hjs _ ?_ (cmp_Sp t hw _) ?_
      · rw [cmp, ite_eq_left hjs]; exact itc_On t hK hwK _
      · intro i hi
        by_cases h1 : i < D - (j + 1) + 1
        · exact cmp_IU t hs hw' i h1
        · rw [show i = D - j by omega, cmp_ctr t hs (by omega), ih (by omega)]
  have := this s hh le_rfl
  rwa [cmp, ite_eq_left le_rfl, Nat.sub_self, itc] at this

end Propag

section TIext
variable {F : Type*} [Field F] [CharP F 2] {V : Type*} [Fintype V] [LinearOrder V] {t : V → F}

lemma coeff_sq (c : F[X]) (n : ℕ) :
    (c ^ 2).coeff (2 * n) = c.coeff n ^ 2 ∧ (c ^ 2).coeff (2 * n + 1) = 0 := by
  have h := map_frobenius_expand 2 (f := c)
  rw [← h]
  constructor
  · rw [coeff_map, mul_comm, coeff_expand_mul (by norm_num)]; rfl
  · rw [coeff_map, coeff_expand (by norm_num), ite_eq_right (by omega), map_zero]

end TIext

section Cone
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The finite set of vertices of `S` other than the apex. -/
def dn (S : Finset (WithBot V)) : Finset V := Finset.univ.filter fun v => (v : WithBot V) ∈ S

/-- The base inclusion on finite sets. -/
def up (S : Finset V) : Finset (WithBot V) := S.map ⟨(↑), WithBot.coe_injective⟩

@[simp] lemma mem_dn {S : Finset (WithBot V)} {v : V} : v ∈ dn S ↔ (v : WithBot V) ∈ S := by
  simp [dn]

omit [Fintype V] [LinearOrder V] in
@[simp] lemma coe_mem_up {S : Finset V} {v : V} : (v : WithBot V) ∈ up S ↔ v ∈ S := by
  simp [up]

omit [Fintype V] [LinearOrder V] in
@[simp] lemma bot_mem_up {S : Finset V} : (⊥ : WithBot V) ∉ up S := by
  simp [up]

@[simp] lemma dn_up (S : Finset V) : dn (up S) = S := by ext; simp

@[simp] lemma dn_insert_bot (S : Finset (WithBot V)) : dn (insert ⊥ S) = dn S := by
  ext; simp

@[simp] lemma dn_insert (S : Finset (WithBot V)) (v : V) :
    dn (insert (v : WithBot V) S) = insert v (dn S) := by
  ext; simp

lemma up_dn (S : Finset (WithBot V)) : up (dn S) = S.erase ⊥ := by
  ext x
  induction x using WithBot.recBotCoe <;> simp

lemma card_dn (S : Finset (WithBot V)) : (dn S).card = (S.erase ⊥).card := by
  rw [← up_dn, up, Finset.card_map]

omit [LinearOrder V] in
lemma sum_WB {M : Type*} [AddCommMonoid M] (f : WithBot V → M) :
    ∑ x, f x = f ⊥ + ∑ v : V, f v := Fintype.sum_option f

lemma sum_compl_WB {M : Type*} [AddCommMonoid M] (R : Finset (WithBot V)) (f : WithBot V → M) :
    ∑ x ∈ Rᶜ, f x = (if ⊥ ∈ R then 0 else f ⊥) + ∑ v ∈ (dn R)ᶜ, f v := by
  have h1 : ∑ x ∈ Rᶜ, f x = ∑ x, if x ∈ R then 0 else f x := by
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ R), Finset.sum_eq_zero, zero_add]
    · refine Finset.sum_congr (by ext; simp) fun x hx => ?_
      rw [ite_eq_right (Finset.mem_compl.1 hx)]
    · intro x hx; rw [ite_eq_left (Finset.mem_filter.1 hx).2]
  have h2 : ∑ v ∈ (dn R)ᶜ, f v = ∑ v : V, if (v : WithBot V) ∈ R then 0 else f v := by
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V => (v : WithBot V) ∈ R),
      Finset.sum_eq_zero, zero_add]
    · refine Finset.sum_congr (by ext; simp) fun x hx => ?_
      rw [ite_eq_right (by simpa using hx)]
    · intro x hx; rw [ite_eq_left (Finset.mem_filter.1 hx).2]
  rw [h1, h2, sum_WB]

lemma sum_finset_WB {M : Type*} [AddCommMonoid M] (f : Finset (WithBot V) → M) :
    ∑ S, f S = ∑ S : Finset V, f (up S) + ∑ S : Finset V, f (insert ⊥ (up S)) := by
  rw [← Finset.sum_filter_not_add_sum_filter Finset.univ (fun S : Finset (WithBot V) => ⊥ ∈ S)]
  congr 1
  · refine Finset.sum_bij' (fun S _ => dn S) (fun S _ => up S) ?_ ?_ ?_ ?_ ?_
    · simp
    · simp
    · intro S hS
      rw [up_dn, Finset.erase_eq_of_notMem (Finset.mem_filter.1 hS).2]
    · simp
    · intro S hS
      rw [up_dn, Finset.erase_eq_of_notMem (Finset.mem_filter.1 hS).2]
  · refine Finset.sum_bij' (fun S _ => dn S) (fun S _ => insert ⊥ (up S)) ?_ ?_ ?_ ?_ ?_
    · simp
    · simp
    · intro S hS
      rw [up_dn, Finset.insert_erase (Finset.mem_filter.1 hS).2]
    · simp
    · intro S hS
      rw [up_dn, Finset.insert_erase (Finset.mem_filter.1 hS).2]

omit [Fintype V] [LinearOrder V] in
lemma prod_up {M : Type*} [CommMonoid M] (f : WithBot V → M) (S : Finset V) :
    ∏ x ∈ up S, f x = ∏ v ∈ S, f v := by
  rw [up, Finset.prod_map]; rfl

omit [Fintype V] in
lemma prod_bup {M : Type*} [CommMonoid M] (f : WithBot V → M) (S : Finset V) :
    ∏ x ∈ insert ⊥ (up S), f x = f ⊥ * ∏ v ∈ S, f v := by
  rw [Finset.prod_insert bot_mem_up, prod_up]

variable {F : Type*} [Field F] [CharP F 2] {t : V → F}

/-- The parameters on the cone. -/
noncomputable def ct (t : V → F) (x : WithBot V) : RatFunc F :=
  WithBot.recBotCoe RatFunc.X (fun v => RatFunc.C (t v)) x

omit [Fintype V] [LinearOrder V] [CharP F 2] in
@[simp] lemma ct_bot : ct t (⊥ : WithBot V) = RatFunc.X := rfl
omit [Fintype V] [LinearOrder V] [CharP F 2] in
@[simp] lemma ct_coe (v : V) : ct t (v : WithBot V) = RatFunc.C (t v) := rfl

instance : CharP (RatFunc F) 2 := charP_of_injective_algebraMap (algebraMap F (RatFunc F)).injective 2

lemma TI.cone (h : TI t) : TI (ct t) := by
  classical
  intro c hc
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors F[X])
    (Finset.univ.image c)
  have hb' : ∀ S, ∃ p : F[X], algebraMap F[X] (RatFunc F) p =
      algebraMap F[X] (RatFunc F) b * c S := by
    intro S
    obtain ⟨p, hp⟩ := hb (c S) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    exact ⟨p, by rw [hp, Algebra.smul_def]⟩
  choose p hp using hb'
  have hinj := IsFractionRing.injective F[X] (RatFunc F)
  have h1 : ∑ S : Finset V, (p (up S) ^ 2 + X * p (insert ⊥ (up S)) ^ 2) * C (∏ v ∈ S, t v) = 0 := by
    apply hinj
    rw [map_zero, ← mul_zero (algebraMap F[X] (RatFunc F) b ^ 2), ← hc, sum_finset_WB,
      ← Finset.sum_add_distrib, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [prod_up, prod_bup]
    simp only [map_mul, map_add, map_pow, hp, ct_bot, ct_coe, map_prod, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C]
    ring
  have h2 : ∀ n, (∑ S : Finset V, (p (up S)).coeff n ^ 2 * ∏ v ∈ S, t v = 0) ∧
      ∑ S : Finset V, (p (insert ⊥ (up S))).coeff n ^ 2 * ∏ v ∈ S, t v = 0 := by
    intro n
    constructor
    · have := congrArg (fun q => q.coeff (2 * n)) h1
      simp only [finsetSum_coeff, coeff_mul_C, coeff_add, coeff_zero, (coeff_sq _ n).1] at this
      rw [← this]
      refine Finset.sum_congr rfl fun S _ => ?_
      rcases n with _ | n
      · simp
      · rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, coeff_X_mul, (coeff_sq _ n).2, add_zero]
    · have := congrArg (fun q => q.coeff (2 * n + 1)) h1
      simp only [finsetSum_coeff, coeff_mul_C, coeff_add, coeff_zero, (coeff_sq _ n).2, coeff_X_mul,
        (coeff_sq _ n).1, zero_add] at this
      exact this
  have hb0 : algebraMap F[X] (RatFunc F) b ≠ 0 := fun h0 =>
    nonZeroDivisors.coe_ne_zero b (hinj (by rw [h0, map_zero]))
  have h3 : ∀ S, p S = 0 → c S = 0 := fun S hS => by
    have := hp S
    rw [hS, map_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hb0
  funext S
  apply h3
  ext n
  by_cases hS : ⊥ ∈ S
  · have := congrFun (h _ (h2 n).2) (dn S)
    simpa [up_dn, Finset.insert_erase hS] using this
  · have := congrFun (h _ (h2 n).1) (dn S)
    simpa [up_dn, Finset.erase_eq_of_notMem hS] using this

/-- The factor of `v` in the cone. -/
noncomputable def fac (t : V → F) (v : V) : RatFunc F := RatFunc.C (t v) + RatFunc.X

omit [Fintype V] [LinearOrder V] [CharP F 2] in
lemma fac_ne_zero (v : V) : fac t v ≠ 0 := by
  have h : fac t v = algebraMap F[X] (RatFunc F) (X + C (t v)) := by
    rw [map_add, RatFunc.algebraMap_X, RatFunc.algebraMap_C, add_comm]; rfl
  rw [h, Ne, map_eq_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))]
  exact X_add_C_ne_zero _

/-- The rescaled weight on the base. -/
noncomputable def bw (t : V → F) (w : Finset V → F) (S : Finset V) : RatFunc F :=
  (∏ v ∈ S, fac t v)⁻¹ * RatFunc.C (w S)

/-- The weight on the cone. -/
noncomputable def cw (t : V → F) (w : Finset V → F) (S : Finset (WithBot V)) : RatFunc F :=
  if ⊥ ∈ S then ctr (fun _ => 1) (bw t w) (dn S) else bw t w (dn S)

omit [CharP F 2] in
lemma bw_ctr {r : ℕ} {w : Finset V → F} (hw : IU t r w) {i : ℕ} (hi : i < r) :
    ctr (fun v => RatFunc.C (t v) ^ i * fac t v) (bw t w) = 0 := by
  funext R
  have h1 := congrFun (hw i hi) R
  have h2 : ctr (fun v => RatFunc.C (t v) ^ i * fac t v) (bw t w) R =
      (∏ v ∈ R, fac t v)⁻¹ * RatFunc.C (ctr (fun v => t v ^ i) w R) := by
    rw [ctr, ctr, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have := fac_ne_zero (t := t) v
    rw [bw, Finset.prod_insert (Finset.mem_compl.1 hv), mul_inv, map_mul, map_pow]
    field_simp
  rw [h2, h1]; simp

omit [CharP F 2] in
lemma cw_ctr (b : WithBot V → RatFunc F) (w : Finset V → F) (R : Finset (WithBot V)) :
    ctr b (cw t w) R = if ⊥ ∈ R then ctr (fun _ => 1) (ctr (fun v : V => b v) (bw t w)) (dn R) else
      b ⊥ * ctr (fun _ => 1) (bw t w) (dn R) + ctr (fun v : V => b v) (bw t w) (dn R) := by
  rw [ctr, sum_compl_WB]
  split_ifs with h
  · rw [zero_add, ctr_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [cw, ite_eq_left (Finset.mem_insert_of_mem h), dn_insert]
  · congr 1
    · rw [cw, ite_eq_left (Finset.mem_insert_self _ _), dn_insert_bot]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [cw, ite_eq_right (by simp [h]), dn_insert]

lemma cw_IU {r : ℕ} {w : Finset V → F} (hw : IU t r w) : IU (ct t) (r + 1) (cw t w) := by
  intro i
  induction i with
  | zero =>
    intro _
    funext R
    rw [cw_ctr]
    split_ifs
    · simp only [pow_zero]; rw [ctr_self]; rfl
    · simp only [pow_zero, one_mul]
      exact CharTwo.add_self_eq_zero (R := RatFunc F) _
  | succ i ih =>
    intro hi
    have h1 : ctr (fun x => ct t x ^ (i + 1)) (cw t w) =
        ctr (fun x => ct t x ^ i * (ct t x + RatFunc.X)) (cw t w) +
          (RatFunc.X : RatFunc F) • ctr (fun x => ct t x ^ i) (cw t w) := by
      funext R
      simp only [ctr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      linear_combination (-(ct t v ^ i * cw t w (insert v R))) *
        CharTwo.add_self_eq_zero (RatFunc.X : RatFunc F)
    rw [h1, ih (by omega), smul_zero, add_zero]
    funext R
    have h2 := bw_ctr hw (i := i) (by omega)
    rw [cw_ctr]
    simp only [ct_bot]
    change (if _ then ctr _ (ctr (fun v => RatFunc.C (t v) ^ i * fac t v) (bw t w)) _ else
      _ + ctr (fun v => RatFunc.C (t v) ^ i * fac t v) (bw t w) _) = 0
    rw [h2, ctr_zero, CharTwo.add_self_eq_zero]
    simp

omit [CharP F 2] in
lemma cw_Sp {h : ℕ} {w : Finset V → F} (hw : Sp (h + 1) w) : Sp (h + 1) (cw t w) := by
  have hb : Sp (h + 1) (bw t w) := fun S hS => by rw [bw, hw S hS, map_zero, mul_zero]
  intro S hS
  rw [cw]
  split_ifs with h1
  · refine ctr_Sp _ hb _ ?_
    rw [card_dn, Finset.card_erase_of_mem h1]
    have := Finset.card_pos.2 ⟨_, h1⟩
    omega
  · refine hb _ ?_
    rwa [card_dn, Finset.erase_eq_of_notMem h1]

omit [CharP F 2] in
lemma cw_On {K : Finset V → Prop} (hK : ∀ S T, T ⊆ S → K S → K T) {w : Finset V → F}
    (hw : On K w) : On (fun S => K (dn S)) (cw t w) := by
  have hb : On K (bw t w) := fun S hS => hw S fun h => hS (by rw [bw, h, map_zero, mul_zero])
  intro S hS
  rw [cw] at hS
  split_ifs at hS with h1
  · exact ctr_On hK _ hb _ hS
  · exact hb _ hS

/-- The cone over an embedded complex is embedded in one dimension higher. -/
lemma Emb.cone {K : Finset V → Prop} {D : ℕ} (hE : Emb K D) :
    Emb (fun S : Finset (WithBot V) => K (dn S)) (D + 1) := by
  obtain ⟨φ, hφ, hi⟩ := hE
  have hcell : ∀ S : Finset (WithBot V), ∀ x ∈ Cell S, (fun v : V => x v) ∈ Cell (dn S) :=
    fun S x hx => ⟨fun v => hx.1 v, fun v hv => hx.2 v (by simpa using hv)⟩
  refine ⟨fun x => Fin.snoc (α := fun _ => ℝ) (φ fun v : V => x v) (x ⊥), ?_, ?_⟩
  · refine continuousOn_pi.2 fun i => ?_
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]; exact (continuous_apply _).continuousOn
    · simp only [Fin.snoc_castSucc]
      refine (continuousOn_pi.1 hφ i).comp
        (continuous_pi fun v => continuous_apply _).continuousOn ?_
      intro x hx
      obtain ⟨S, hS, hx⟩ := Set.mem_iUnion₂.1 hx
      exact Set.mem_iUnion₂.2 ⟨dn S, hS, hcell S x hx⟩
  · intro S T hS hT hd x hx y hy hxy
    have h1 : x ⊥ = y ⊥ := by simpa using congrFun hxy (Fin.last D)
    have h2 : (φ fun v : V => x v) = φ fun v : V => y v := by
      funext i; simpa using congrFun hxy i.castSucc
    have h3 := hi (dn S) (dn T) hS hT (Finset.disjoint_left.2 fun v hv hv' =>
      Finset.disjoint_left.1 hd (mem_dn.1 hv) (mem_dn.1 hv')) _ (hcell S x hx) _ (hcell T y hy) h2
    have h4 : x ⊥ = 0 ∧ y ⊥ = 0 := by
      by_cases h : ⊥ ∈ S
      · have := hy.2 ⊥ (Finset.disjoint_left.1 hd h); exact ⟨h1.trans this, this⟩
      · have := hx.2 ⊥ h; exact ⟨this, h1.symm.trans this⟩
    constructor <;> funext v <;> induction v using WithBot.recBotCoe
    · exact h4.1
    · exact congrFun h3.1 _
    · exact h4.2
    · exact congrFun h3.2 _

lemma Pz_even (ht : TI t) {K : Finset V → Prop} (hK : ∀ S T, T ⊆ S → K S → K T) {D : ℕ}
    (hE : Emb K D) (hD : Even D) {j : ℕ} (hj : D + 2 ≤ 2 * j) (hj' : j ≤ D) : Pz t K D j := by
  obtain ⟨k, hk⟩ := hD
  refine Pz_le ht.inj hK (i := k + 1) (by omega) hj' ?_
  intro u hu hs hi
  have h1 := Pz_odd (t := ct t) (K := fun S : Finset (WithBot V) => K (dn S)) (D := D + 1)
    (j := k + 1) ht.cone (fun S T h => hK _ _ fun v hv => mem_dn.2 (h (mem_dn.1 hv))) hE.cone
    ⟨k, by omega⟩ (by omega) (by omega) (cw t u) (cw_On hK hu) (cw_Sp hs)
    (by have := cw_IU hi
        rwa [show D - (k + 1) + 2 + 1 = D + 1 - (k + 1) + 2 by omega] at this)
  funext S
  have h2 := congrFun h1 (up S)
  rw [cw, ite_eq_right bot_mem_up, dn_up, bw] at h2
  have h3 : (∏ v ∈ S, fac t v)⁻¹ ≠ 0 := inv_ne_zero (Finset.prod_ne_zero_iff.2 fun v _ => fac_ne_zero v)
  exact (map_eq_zero _).1 ((mul_eq_zero.1 h2).resolve_left h3)

/-- **Main vanishing theorem.** -/
theorem ext_main (ht : TI t) {K : Finset V → Prop} (hK : ∀ S T, T ⊆ S → K S → K T) {D s : ℕ}
    (hE : Emb K D) (hDs : D < 2 * s) (hs : s ≤ D) {w : Finset V → F} (hwK : On K w) (hw : Sp s w)
    (hw' : IU t (D - s + 1) w) (h0 : itc t (D - s + 1) w (2 * s - D) = 0) : w = 0 := by
  have h0' : cmp t D s w (D - s) = 0 := by
    rwa [cmp, ite_eq_left (by omega), show s - (D - s) = 2 * s - D by omega]
  refine top_of_Pz hK hs hwK hw hw' (h := (D + 1) / 2) (by omega) ?_
    (core ht hK hE hDs hs hwK hw hw' h0')
  intro j hj hjs
  rcases Nat.even_or_odd D with he | ho
  · exact Pz_even ht hK hE he (by obtain ⟨k, hk⟩ := he; omega) (by omega)
  · exact Pz_odd ht hK hE ho (by omega) (by omega)

end Cone

end EmbShift
