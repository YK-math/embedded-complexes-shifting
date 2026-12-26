module

public import EmbShift.Aniso

@[expose] public section

/-! The central case: a weight system on a complex embedded in a sphere vanishes in the middle. -/

namespace EmbShift

variable {F : Type*} [Field F] {V : Type*} [Fintype V] [LinearOrder V] (t : V → F)

/-- The square-free monomials in `t` are linearly independent over the subfield of squares. -/
def TI : Prop := ∀ c : Finset V → F, ∑ S, c S ^ 2 * ∏ v ∈ S, t v = 0 → c = 0

variable {t} [CharP F 2]

lemma TI.inj (h : TI t) : Function.Injective t := by
  intro a b hab
  by_contra hne
  have h1 := h (fun S => if S = {a} ∨ S = {b} then 1 else 0) (by
    have hd : ({a} : Finset V) ≠ {b} := fun h => hne (Finset.singleton_injective h)
    have : ∀ S : Finset V, (if S = {a} ∨ S = {b} then (1 : F) else 0) ^ 2 * ∏ v ∈ S, t v =
        (if S = {a} then t a else 0) + (if S = {b} then t b else 0) := by
      intro S
      by_cases h1 : S = {a}
      · subst h1; simp [hd]
      · by_cases h2 : S = {b}
        · subst h2; simp [hd.symm]
        · simp [h1, h2]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hab]
    exact CharTwo.add_self_eq_zero _)
  simpa using congrFun h1 {a}

lemma TI.Qs_eq_zero (h : TI t) {u : Finset V → F} (hu : Qs t u = 0) : u = 0 := by
  have h1 := h (fun S => Δ t S * u S) (by simpa only [Qs, mul_pow] using hu)
  funext S
  exact (mul_eq_zero.1 (congrFun h1 S)).resolve_left (Δ_ne_zero t h.inj S)

variable (t)

/-- Iterated contractions of `w`. -/
def itc (r : ℕ) (w : Finset V → F) : ℕ → Finset V → F
  | 0 => w
  | k + 1 => ctr (fun v => t v ^ (r + k)) (itc r w k)

/-- `w` is supported on `K`. -/
def On (K : Finset V → Prop) (w : Finset V → F) : Prop := ∀ S, w S ≠ 0 → K S

omit [CharP F 2] in
lemma ctr_On {K : Finset V → Prop} (hK : ∀ S T, T ⊆ S → K S → K T) (b : V → F)
    {w : Finset V → F} (hw : On K w) : On K (ctr b w) := by
  intro R hR
  obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hR
  exact hK _ _ (Finset.subset_insert v R) (hw _ (right_ne_zero_of_mul hv))

omit [CharP F 2] in
lemma itc_On {K : Finset V → Prop} (hK : ∀ S T, T ⊆ S → K S → K T) {r : ℕ}
    {w : Finset V → F} (hw : On K w) : ∀ k, On K (itc t r w k)
  | 0 => hw
  | k + 1 => ctr_On hK _ (itc_On hK hw k)

lemma itc_IU {r : ℕ} {w : Finset V → F} (hw : IU t r w) : ∀ k, IU t (r + k) (itc t r w k)
  | 0 => hw
  | k + 1 => IU_ctr t (itc_IU hw k)

omit [CharP F 2] in
lemma itc_Sp {r s : ℕ} {w : Finset V → F} (hw : Sp s w) : ∀ k ≤ s, Sp (s - k) (itc t r w k)
  | 0, _ => hw
  | k + 1, hk => ctr_Sp _ (by
      have := itc_Sp (r := r) hw k (by omega)
      rwa [show s - k = s - (k + 1) + 1 by omega] at this)

/-- The components of the cycle on the deleted join. -/
def cmp (D s : ℕ) (w : Finset V → F) (j : ℕ) : Finset V → F :=
  if j ≤ s then itc t (D - s + 1) w (s - j) else 0

/-- The cycle on the deleted join. -/
noncomputable def cyz (D s : ℕ) (w : Finset V → F) (S T : Finset V) : F :=
  if S.card + T.card = D + 1 then Rr t S T * cmp t D s w S.card S * cmp t D s w T.card T else 0

section
variable {D s : ℕ} {w : Finset V → F}

lemma cmp_IU (hs : s ≤ D) (hw : IU t (D - s + 1) w) {j : ℕ} : IU t (D - j + 1) (cmp t D s w j) := by
  unfold cmp
  split_ifs with h
  · have := itc_IU t hw (s - j)
    rwa [show D - s + 1 + (s - j) = D - j + 1 by omega] at this
  · intro i _; exact ctr_zero _

omit [CharP F 2] in
lemma cmp_Sp (hw : Sp s w) (j : ℕ) : Sp j (cmp t D s w j) := by
  unfold cmp
  split_ifs with h
  · have := itc_Sp t (r := D - s + 1) hw (s - j) (by omega)
    rwa [show s - (s - j) = j by omega] at this
  · intro _ _; rfl

omit [CharP F 2] in
lemma cmp_ctr (hs : s ≤ D) {j : ℕ} (hj : j < s) :
    ctr (fun v => t v ^ (D - j)) (cmp t D s w (j + 1)) = cmp t D s w j := by
  unfold cmp
  rw [ite_eq_left (by omega), ite_eq_left (by omega), show s - j = s - (j + 1) + 1 by omega, itc,
    show D - s + 1 + (s - (j + 1)) = D - j by omega]

lemma cyz_bd (hs : s ≤ D) (hw' : IU t (D - s + 1) w) (h0 : cmp t D s w (D - s) = 0)
    (R T : Finset V) :
    ∑ x ∈ Rᶜ, cyz t D s w (insert x R) T + ∑ x ∈ Tᶜ, cyz t D s w R (insert x T) = 0 := by
  by_cases hc : R.card + T.card = D
  swap
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro x hx
      rw [cyz, ite_eq_right]
      rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hx)]; omega
    · intro x hx
      rw [cyz, ite_eq_right]
      rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hx)]; omega
  -- one half
  have half : ∀ R T : Finset V, R.card + T.card = D →
      ∑ x ∈ Rᶜ, P t T (t x) * cmp t D s w (R.card + 1) (insert x R) * cmp t D s w T.card T =
        cmp t D s w R.card R * cmp t D s w T.card T := by
    intro R T hc
    have h1 : IU t T.card (cmp t D s w (R.card + 1)) :=
      IU_mono t (by omega) (cmp_IU t hs hw' (j := R.card + 1))
    rw [← Finset.sum_mul, sum_P t h1 rfl]
    rcases lt_trichotomy R.card s with h | h | h
    · rw [← cmp_ctr t hs h, show D - R.card = T.card by omega]
    · rw [show T.card = D - s by omega, h0]; simp
    · rw [show cmp t D s w (R.card + 1) = 0 from ite_eq_right (by omega), ctr_zero,
        show cmp t D s w R.card = 0 from ite_eq_right (by omega)]
  have e1 : ∑ x ∈ Rᶜ, cyz t D s w (insert x R) T =
      Rr t R T * (cmp t D s w R.card R * cmp t D s w T.card T) := by
    rw [← half R T hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx := Finset.mem_compl.1 hx
    rw [cyz, Finset.card_insert_of_notMem hx, ite_eq_left (by omega), Rr_insert_left t T hx]
    ring
  have e2 : ∑ x ∈ Tᶜ, cyz t D s w R (insert x T) =
      Rr t R T * (cmp t D s w R.card R * cmp t D s w T.card T) := by
    rw [mul_comm (cmp t D s w R.card R), ← half T R (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx := Finset.mem_compl.1 hx
    rw [cyz, Finset.card_insert_of_notMem hx, ite_eq_left (by omega), Rr_insert_right t R hx]
    ring
  rw [e1, e2]
  exact CharTwo.add_self_eq_zero _

variable {t}

/-- The middle component of the cycle vanishes. -/
theorem core (ht : TI t) {K : Finset V → Prop} (hK : ∀ S T, T ⊆ S → K S → K T) (hE : Emb K D)
    (hDs : D < 2 * s) (hs : s ≤ D) (hwK : On K w) (hw : Sp s w) (hw' : IU t (D - s + 1) w)
    (h0 : cmp t D s w (D - s) = 0) : cmp t D s w ((D + 1) / 2) = 0 := by
  have : NeZero D := ⟨by omega⟩
  have hOn : ∀ j, On K (cmp t D s w j) := by
    intro j
    unfold cmp
    split_ifs
    · exact itc_On t hK hwK _
    · intro S h; exact absurd rfl h
  have hv := vk hE (cyz t D s w)
    (by intro S T
        rw [cyz, cyz, Rr_symm t S T, add_comm S.card]
        split_ifs <;> ring)
    (by intro S T h
        rw [cyz] at h
        split_ifs at h with hc
        · refine ⟨hOn _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
            hOn _ _ (right_ne_zero_of_mul h), ?_, hc⟩
          by_contra hd
          exact h (by rw [Rr_eq_zero t hd]; ring)
        · exact absurd rfl h)
    (cyz_bd t hs hw' h0)
  set h := (D + 1) / 2 with hh
  have key : Bil t (cmp t D s w (D + 1 - h)) (cmp t D s w h) = 0 := by
    rw [← hv]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
    by_cases hc : S.card = D + 1 - h ∧ T.card = h
    · rw [cyz, ite_eq_left (by omega), hc.1, hc.2]
    · have e1 : Rr t S T * cmp t D s w (D + 1 - h) S * cmp t D s w h T = 0 := by
        by_cases h1 : S.card = D + 1 - h
        · rw [cmp_Sp t hw h T fun h2 => hc ⟨h1, h2⟩, mul_zero]
        · rw [cmp_Sp t hw _ S h1]; ring
      rw [e1, zero_mul]
      by_cases h2 : S.card + T.card = D + 1
      · symm
        refine A_zero (by omega) fun hd => ?_
        rw [cyz, Rr_eq_zero t hd]; simp
      · rw [cyz, ite_eq_right h2, zero_mul]
  have hIU : IU t h (cmp t D s w h) := IU_mono t (by omega) (cmp_IU t hs hw')
  have key2 : Bil t (cmp t D s w h) (cmp t D s w h) = 0 := by
    rcases Nat.even_or_odd D with he | ho
    · have e : D + 1 - h = h + 1 := by obtain ⟨k, hk⟩ := he; omega
      have e' : D - h = h := by omega
      rw [e, Bil_succ t (cmp_Sp t hw h) (cmp_Sp t hw (h + 1))
        (IU_mono t (by omega) (cmp_IU t hs hw'))] at key
      have := cmp_ctr t (w := w) hs (j := h) (by omega)
      rw [e'] at this
      rwa [this] at key
    · have e : D + 1 - h = h := by obtain ⟨k, hk⟩ := ho; omega
      rwa [e] at key
  rw [aniso t ht.inj (cmp_Sp t hw h) hIU] at key2
  exact ht.Qs_eq_zero key2

end

end EmbShift
