module

public import EmbShift.Base
public import EmbShift.Cyc
public import EmbShift.Geo

@[expose] public section

/-! Exterior algebraic shifting. -/

namespace EmbShift

variable {N : ℕ}

section Ring
variable {E : Type*} [CommRing E] (a : Matrix (Fin N) (Fin N) E)

lemma card_lt_emb {T : Finset (Fin N)} {n : ℕ} (h : T.card = n) (j : Fin n) :
    (T.filter (· < T.orderEmbOfFin h j)).card = j := by
  have : T.filter (· < T.orderEmbOfFin h j) =
      (Finset.univ.filter (· < j)).map (T.orderEmbOfFin h).toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      have : x ∈ Set.range (T.orderEmbOfFin h) := by rw [Finset.range_orderEmbOfFin]; exact h1
      obtain ⟨i, rfl⟩ := this
      exact ⟨i, (T.orderEmbOfFin h).lt_iff_lt.1 h2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem _ _ _, (T.orderEmbOfFin h).lt_iff_lt.2 hi⟩
  rw [this, Finset.card_map, ← Fin.card_Iio j]
  congr 1
  ext x; simp

/-- Expansion of a determinant along a new row. -/
lemma cross_eq (v : Fin N) {R T : Finset (Fin N)} (h : T.card = R.card + 1) :
    ∑ x ∈ T, (-1) ^ (T.filter (· < x)).card * a v x * minor a R (T.erase x) =
      (a.submatrix (Fin.cons v (R.orderEmbOfFin rfl) : Fin (R.card + 1) → Fin N)
        (T.orderEmbOfFin h)).det := by
  rw [Matrix.det_succ_row_zero]
  have hT : T = Finset.univ.map (T.orderEmbOfFin h).toEmbedding := by
    rw [← Finset.coe_inj]; simp
  conv_lhs => rw [show ∑ x ∈ T, (-1) ^ (T.filter (· < x)).card * a v x * minor a R (T.erase x) =
    ∑ x ∈ Finset.univ.map (T.orderEmbOfFin h).toEmbedding,
      (-1) ^ (T.filter (· < x)).card * a v x * minor a R (T.erase x) by rw [← hT]]
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : T.orderEmbOfFin h j ∈ T := Finset.orderEmbOfFin_mem _ _ _
  have hc : (T.erase (T.orderEmbOfFin h j)).card = R.card := by
    rw [Finset.card_erase_of_mem hj]; omega
  change (-1) ^ (T.filter (· < T.orderEmbOfFin h j)).card * a v (T.orderEmbOfFin h j) *
    minor a R (T.erase (T.orderEmbOfFin h j)) = _
  rw [card_lt_emb, minor, dite_eq_left hc, Matrix.submatrix_apply, Fin.cons_zero]
  congr 2
  have : (T.orderEmbOfFin h) ∘ j.succAbove = (T.erase (T.orderEmbOfFin h j)).orderEmbOfFin hc := by
    refine Finset.orderEmbOfFin_unique hc (fun x => ?_) ?_
    · refine Finset.mem_erase.2 ⟨fun he => ?_, Finset.orderEmbOfFin_mem _ _ _⟩
      exact Fin.succAbove_ne j x ((T.orderEmbOfFin h).injective he)
    · exact (T.orderEmbOfFin h).strictMono.comp (Fin.strictMono_succAbove j)
  rw [Matrix.submatrix_submatrix, this]
  rfl

lemma minor_eq {S T : Finset (Fin N)} {n : ℕ} (hS : S.card = n) (hT : T.card = n) :
    minor a S T = (a.submatrix (S.orderEmbOfFin hS) (T.orderEmbOfFin hT)).det := by
  subst hS
  rw [minor, dite_eq_left hT]

lemma cross_mem {v : Fin N} {R T : Finset (Fin N)} (hv : v ∈ R) :
    ∑ x ∈ T, (-1) ^ (T.filter (· < x)).card * a v x * minor a R (T.erase x) = 0 := by
  by_cases h : T.card = R.card + 1
  · rw [cross_eq a v h]
    have : v ∈ Set.range (R.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hv
    obtain ⟨i, hi⟩ := this
    refine Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm ?_
    funext j
    simp [hi]
  · refine Finset.sum_eq_zero fun x hx => ?_
    rw [minor, dite_eq_right, mul_zero]
    rw [Finset.card_erase_of_mem hx]
    have := Finset.card_pos.2 ⟨x, hx⟩
    omega

/-- Inserting a row changes the minors by a sign that does not depend on the columns. -/
lemma cross_notMem {v : Fin N} {R : Finset (Fin N)} (hv : v ∉ R) : ∃ ε : ℤˣ, ∀ T : Finset (Fin N),
    ∑ x ∈ T, (-1) ^ (T.filter (· < x)).card * a v x * minor a R (T.erase x) =
      ((ε : ℤ) : E) * minor a (insert v R) T := by
  have hc : (insert v R).card = R.card + 1 := Finset.card_insert_of_notMem hv
  let g : Fin (R.card + 1) → Fin N := Fin.cons v (R.orderEmbOfFin rfl)
  have hgm : ∀ i, g i ∈ insert v R := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [g]
    · simp only [g, Fin.cons_succ]
      exact Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem _ _ _)
  have hgi : Function.Injective g := by
    refine Fin.cons_injective_iff.2 ⟨?_, (R.orderEmbOfFin rfl).injective⟩
    rw [Finset.range_orderEmbOfFin]; exact hv
  let e := (insert v R).orderIsoOfFin hc
  let σ₀ : Fin (R.card + 1) → Fin (R.card + 1) := fun i => e.symm ⟨g i, hgm i⟩
  have hσ₀ : Function.Injective σ₀ := fun i j hij =>
    hgi (congrArg Subtype.val (e.symm.injective hij))
  let σ : Equiv.Perm (Fin (R.card + 1)) := Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.1 hσ₀)
  have hσ : ∀ i, (insert v R).orderEmbOfFin hc (σ i) = g i := by
    intro i
    change ((e (e.symm ⟨g i, hgm i⟩) : (insert v R : Finset (Fin N))) : Fin N) = g i
    rw [OrderIso.apply_symm_apply]
  refine ⟨Equiv.Perm.sign σ, fun T => ?_⟩
  by_cases h : T.card = R.card + 1
  · rw [cross_eq a v h]
    have h1 : a.submatrix g (T.orderEmbOfFin h) =
        (a.submatrix ((insert v R).orderEmbOfFin hc) (T.orderEmbOfFin h)).submatrix σ id := by
      ext i j; simp [hσ]
    change (a.submatrix g (T.orderEmbOfFin h)).det = _
    rw [h1, Matrix.det_permute, minor_eq a hc h]
  · rw [minor, dite_eq_right (by omega), mul_zero]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [minor, dite_eq_right, mul_zero]
    rw [Finset.card_erase_of_mem hx]
    have := Finset.card_pos.2 ⟨x, hx⟩
    omega

variable (K : PreAbstractSimplicialComplex (Fin N))

lemma isFace_down : ∀ S T : Finset (Fin N), T ⊆ S → IsFace K S → IsFace K T := Fc_down K

open Classical in
/-- Multiplication by `f_v` on the exterior face ring. -/
noncomputable def wedge (v : Fin N) : (Finset (Fin N) → E) →ₗ[E] (Finset (Fin N) → E) where
  toFun u T := if IsFace K T then
    ∑ x ∈ T, (-1) ^ (T.filter (· < x)).card * a v x * u (T.erase x) else 0
  map_add' u w := by
    funext T
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    split_ifs <;> simp
  map_smul' c u := by
    funext T
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_ite, mul_zero, Finset.mul_sum]
    split_ifs
    · exact Finset.sum_congr rfl fun x _ => by ring
    · rfl

lemma wedge_extRow (v : Fin N) (R : Finset (Fin N)) :
    (v ∈ R → wedge a K v (extRow K a R) = 0) ∧
      (v ∉ R → ∃ ε : ℤˣ, wedge a K v (extRow K a R) = ((ε : ℤ) : E) • extRow K a (insert v R)) := by
  classical
  have h : ∀ T, IsFace K T → wedge a K v (extRow K a R) T =
      ∑ x ∈ T, (-1) ^ (T.filter (· < x)).card * a v x * minor a R (T.erase x) := by
    intro T hT
    simp only [wedge, LinearMap.coe_mk, AddHom.coe_mk]
    rw [ite_eq_left hT]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [extRow, ite_eq_left (isFace_down K _ _ (Finset.erase_subset _ _) hT)]
  have h' : ∀ T, ¬ IsFace K T → wedge a K v (extRow K a R) T = 0 := by
    intro T hT
    simp only [wedge, LinearMap.coe_mk, AddHom.coe_mk]
    exact ite_eq_right hT
  constructor
  · intro hv
    funext T
    by_cases hT : IsFace K T
    · rw [h T hT, cross_mem a hv]; rfl
    · exact h' T hT
  · intro hv
    obtain ⟨ε, hε⟩ := cross_notMem a hv
    refine ⟨ε, ?_⟩
    funext T
    rw [Pi.smul_apply, extRow, smul_eq_mul]
    by_cases hT : IsFace K T
    · rw [h T hT, hε, ite_eq_left hT]
    · rw [h' T hT, ite_eq_right hT, mul_zero]

/-- Relations between the rows are preserved by adding rows. -/
lemma span_union {G : Finset (Fin N)} {𝓡 : Set (Finset (Fin N))}
    (h : extRow K a G ∈ Submodule.span E (extRow K a '' 𝓡)) (A : Finset (Fin N))
    (hA : Disjoint A G) : extRow K a (A ∪ G) ∈
      Submodule.span E (extRow K a '' ((A ∪ ·) '' {R ∈ 𝓡 | Disjoint A R})) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using h
  | insert v A hv ih =>
    rw [Finset.disjoint_insert_left] at hA
    have h1 := ih hA.2
    have h2 := Submodule.mem_map_of_mem (f := wedge a K v) h1
    rw [Submodule.map_span] at h2
    obtain ⟨ε, hε⟩ := (wedge_extRow a K v (A ∪ G)).2 (by simp [hv, hA.1])
    rw [hε] at h2
    have h3 := Submodule.smul_mem _ (((ε : ℤ) : E)) h2
    rw [smul_smul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one, one_smul, ← Finset.insert_union] at h3
    refine Submodule.span_le.2 ?_ h3
    rintro _ ⟨_, ⟨_, ⟨R, ⟨hR, hd⟩, rfl⟩, rfl⟩, rfl⟩
    by_cases hvR : v ∈ A ∪ R
    · rw [(wedge_extRow a K v (A ∪ R)).1 hvR]; exact Submodule.zero_mem _
    · obtain ⟨ε, hε⟩ := (wedge_extRow a K v (A ∪ R)).2 hvR
      simp only
      rw [hε]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨R, ⟨hR, ?_⟩, rfl⟩, ?_⟩)
      · rw [Finset.disjoint_insert_left]
        exact ⟨fun h => hvR (Finset.mem_union_right _ h), hd⟩
      · simp only [Finset.insert_union]

end Ring

section CharTwo
variable {F : Type*} [Field F] [CharP F 2]

/-- The pairing of `w` with `f_R`. -/
noncomputable def pr (a : Matrix (Fin N) (Fin N) F) (R : Finset (Fin N)) (w : Finset (Fin N) → F) :
    F := ∑ T, minor a R T * w T

lemma unit_two (ε : ℤˣ) : ((ε : ℤ) : F) = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · simp [CharTwo.neg_eq]

lemma neg_one_pow_two (n : ℕ) : (-1 : F) ^ n = 1 := by rw [CharTwo.neg_eq, one_pow]

lemma pr_ctr (a : Matrix (Fin N) (Fin N) F) (R : Finset (Fin N)) (w : Finset (Fin N) → F)
    (v : Fin N) : pr a R (ctr (a v) w) = if v ∈ R then 0 else pr a (insert v R) w := by
  have h1 : pr a R (ctr (a v) w) = ∑ T, (∑ x ∈ T, (-1) ^ (T.filter (· < x)).card * a v x *
      minor a R (T.erase x)) * w T := by
    have := sum_erase fun S T => ∑ x ∈ S \ T, a v x * minor a R T * w S
    have e : ∀ T, minor a R T * ctr (a v) w T =
        ∑ x ∈ Tᶜ, ∑ y ∈ (insert x T) \ T, a v y * minor a R T * w (insert x T) := by
      intro T
      rw [ctr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.insert_sdiff_of_notMem _ (Finset.mem_compl.1 hx), Finset.sdiff_self,
        insert_empty_eq, Finset.sum_singleton]
      ring
    rw [pr]
    simp only [e]
    rw [← this]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sdiff_erase_self hx, Finset.sum_singleton, neg_one_pow_two, one_mul]
  rw [h1]
  split_ifs with h
  · simp only [cross_mem a h, zero_mul, Finset.sum_const_zero]
  · obtain ⟨ε, hε⟩ := cross_notMem a h
    simp only [hε, unit_two, one_mul]
    rfl

variable {t : Fin N → F}

/-- The Vandermonde matrix. -/
def vm (t : Fin N → F) : Matrix (Fin N) (Fin N) F := fun i j => t j ^ (i : ℕ)

lemma pr_complete (ht : Function.Injective t) : ∀ (n : ℕ) (w : Finset (Fin N) → F), Sp n w →
    (∀ R : Finset (Fin N), R.card = n → pr (vm t) R w = 0) → w = 0 := by
  intro n
  induction n with
  | zero =>
    intro w hw h
    funext S
    by_cases hS : S.card = 0
    · have h1 := h ∅ rfl
      rw [pr, Finset.sum_eq_single ∅] at h1
      · rw [minor_eq _ Finset.card_empty Finset.card_empty, Matrix.det_fin_zero, one_mul] at h1
        rw [Finset.card_eq_zero.1 hS]; exact h1
      · intro T _ hT
        rw [hw T (by rwa [Ne, Finset.card_eq_zero]), mul_zero]
      · intro h; simp at h
    · exact hw S hS
  | succ n ih =>
    intro w hw h
    have h1 : ∀ i : Fin N, ctr (vm t i) w = 0 := by
      intro i
      refine ih _ (ctr_Sp _ hw) fun R hR => ?_
      rw [pr_ctr]
      split_ifs with hi
      · rfl
      · exact h _ (by rw [Finset.card_insert_of_notMem hi, hR])
    funext S
    by_cases hS : S.card = n + 1
    · obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
      have h2 : IU t N w := fun i hi => h1 ⟨i, hi⟩
      have h3 := sum_P_lt t h2 (T := Finset.univ.erase v) (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
        have := v.2; omega) (S.erase v)
      rw [Finset.sum_eq_single v] at h3
      · rw [Finset.insert_erase hv] at h3
        exact (mul_eq_zero.1 h3).resolve_left (P_ne_zero t ht (Finset.notMem_erase _ _))
      · intro x _ hx
        rw [P_root t (Finset.mem_erase.2 ⟨hx, Finset.mem_univ _⟩), zero_mul]
      · intro h; simp at h
    · exact hw S hS

/-- The rows preceding a bad set detect every functional supported on faces. -/
lemma ext_detect (ht : TI t) {K : PreAbstractSimplicialComplex (Fin N)} {D q : ℕ}
    (hE : Emb (IsFace K) D) (hq : 2 * q < D) (hN : D - q < N) {w : Finset (Fin N) → F}
    (hwK : On (IsFace K) w) (hw : Sp (D - q) w)
    (h : ∀ R : Finset (Fin N), R.card = D - q → ((∃ v ∈ R, (v : ℕ) ≤ q) ∨
      ∀ v : Fin N, q < (v : ℕ) → (v : ℕ) ≤ D - q → v ∈ R) → pr (vm t) R w = 0) : w = 0 := by
  have hsub : D - (D - q) = q := by omega
  have hw1 : Sp (D - q - 1 + 1) w := by rwa [show D - q - 1 + 1 = D - q by omega]
  have hI : IU t (D - (D - q) + 1) w := by
    intro i hi
    refine pr_complete ht.inj (D - q - 1) (ctr (vm t ⟨i, by omega⟩) w) (ctr_Sp _ hw1) fun R hR => ?_
    rw [pr_ctr]
    split_ifs with hi'
    · rfl
    · exact h _ (by rw [Finset.card_insert_of_notMem hi', hR]; omega)
        (Or.inl ⟨_, Finset.mem_insert_self _ _, by simp only; omega⟩)
  refine ext_main ht (isFace_down K) hE (by omega) (by omega) hwK hw hI ?_
  have key : ∀ j, j ≤ D - 2 * q → ∀ R : Finset (Fin N), R.card + j = D - q →
      (∀ v : Fin N, q + j < (v : ℕ) → (v : ℕ) ≤ D - q → v ∈ R) →
      pr (vm t) R (itc t (D - (D - q) + 1) w j) = 0 := by
    intro j
    induction j with
    | zero => exact fun _ R hR h1 => h R hR (Or.inr h1)
    | succ j ih =>
      intro hj R hR h1
      have h2 : D - (D - q) + 1 + j < N := by omega
      change pr (vm t) R (ctr (vm t ⟨D - (D - q) + 1 + j, h2⟩) _) = 0
      rw [pr_ctr]
      split_ifs with hi
      · rfl
      · refine ih (by omega) _ (by rw [Finset.card_insert_of_notMem hi]; omega) fun v h3 h4 => ?_
        by_cases h5 : (v : ℕ) = D - (D - q) + 1 + j
        · rw [show v = ⟨D - (D - q) + 1 + j, h2⟩ from Fin.ext h5]
          exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (h1 v (by omega) h4)
  refine pr_complete ht.inj q _ ?_ fun R hR => ?_
  · have := itc_Sp t (r := D - (D - q) + 1) hw (2 * (D - q) - D) (by omega)
    rwa [show D - q - (2 * (D - q) - D) = q by omega] at this
  · exact key _ (by omega) R (by omega) fun v h1 h2 => by omega

end CharTwo

/-- The generic matrix over the integers. -/
noncomputable def gm (N : ℕ) : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N × Fin N) ℤ) :=
  fun i j => MvPolynomial.X (i, j)

lemma map_minor {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (a : Matrix (Fin N) (Fin N) A) (S T : Finset (Fin N)) :
    φ (minor a S T) = minor (φ.mapMatrix a) S T := by
  unfold minor
  split_ifs
  · rw [RingHom.map_det]; rfl
  · exact map_zero φ

/-- Exterior shifting of a complex embedded in a sphere. -/
theorem extShift_subset {K : PreAbstractSimplicialComplex (Fin N)} {D : ℕ}
    (hE : Emb (IsFace K) D) {E : Type*} [Field E] (a : Matrix (Fin N) (Fin N) E)
    (ha : Function.Injective (MvPolynomial.eval₂Hom (Int.castRingHom E)
      fun p : Fin N × Fin N => a p.1 p.2)) :
    extShift K a ⊆ cyc D N := by
  classical
  intro H hH
  by_contra hcyc
  refine hH ?_
  -- `H` has at most `D` elements
  have hHD : H.card ≤ D := by
    by_contra hlt
    refine hH ?_
    have : extRow K a H = 0 := by
      funext T
      rw [extRow]
      split_ifs with hT
      · rw [minor, dite_eq_right]; rfl
        have := dim_le (isFace_down K) hE hT
        omega
      · rfl
    rw [this]; exact Submodule.zero_mem _
  obtain ⟨q, b, hDN, hG, hqb, hbs, hbH⟩ := exists_of_notMem_cyc hHD hcyc
  set G := H.filter fun v : Fin N => q < (v : ℕ) with hGdef
  let κ := {R : Finset (Fin N) // R.card = D - q ∧ ((∃ v ∈ R, (v : ℕ) ≤ q) ∨
      ∀ v : Fin N, q < (v : ℕ) → (v : ℕ) ≤ D - q → v ∈ R)}
  let ι := {T : Finset (Fin N) // T.card = D - q ∧ IsFace K T}
  let R : κ → ι → MvPolynomial (Fin N × Fin N) ℤ := fun r T => minor (gm N) r.1 T.1
  let φ : MvPolynomial (Fin N × Fin N) ℤ →+* GF (Fin N) :=
    MvPolynomial.eval₂Hom (Int.castRingHom _) fun p => vm (gt (Fin N)) p.1 p.2
  let ψ : MvPolynomial (Fin N × Fin N) ℤ →+* E :=
    MvPolynomial.eval₂Hom (Int.castRingHom E) fun p => a p.1 p.2
  have hφ : φ.mapMatrix (gm N) = vm (gt (Fin N)) := by
    ext i j; simp [φ, gm]
  have hψ : ψ.mapMatrix (gm N) = a := by
    ext i j; simp [ψ, gm]
  have h1 : Submodule.span (GF (Fin N)) (Set.range fun k i => φ (R k i)) = ⊤ := by
    by_contra hne
    obtain ⟨x, hx⟩ : ∃ x, x ∉ Submodule.span (GF (Fin N)) (Set.range fun k i => φ (R k i)) := by
      by_contra h; push Not at h; exact hne (Submodule.eq_top_iff'.2 h)
    obtain ⟨f, hfx, hf⟩ := Submodule.exists_le_ker_of_notMem hx
    let w : Finset (Fin N) → GF (Fin N) := fun T =>
      if h : T.card = D - q ∧ IsFace K T then f (Pi.single ⟨T, h⟩ 1) else 0
    have hfw : ∀ u : ι → GF (Fin N), f u = ∑ T : ι, u T * w T.1 := by
      intro u
      conv_lhs => rw [← Finset.univ_sum_single u, map_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [show Pi.single T (u T) = u T • (Pi.single T 1 : ι → GF (Fin N)) by
        rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
      simp only [w]
      rw [dite_eq_left T.2]
    have hw0 : w = 0 := by
      refine ext_detect TI_gt hE (q := q) (by omega) (by have := b.2; omega) ?_ ?_ ?_
      · intro T hT
        by_contra h
        exact hT (dite_eq_right fun h' => h h'.2)
      · intro T hT
        exact dite_eq_right fun h' => hT h'.1
      · intro R' hR' hR''
        have h2 : f (fun i => φ (R ⟨R', hR', hR''⟩ i)) = 0 :=
          hf (Submodule.subset_span ⟨⟨R', hR', hR''⟩, rfl⟩)
        rw [hfw] at h2
        rw [pr, ← h2]
        symm
        have e : ∀ T : ι, φ (R ⟨R', hR', hR''⟩ T) * w T.1 =
            (fun T => minor (vm (gt (Fin N))) R' T * w T) T.1 := by
          intro T
          simp only [R]
          rw [map_minor, hφ]
        simp only [e]
        rw [← Finset.sum_subtype (Finset.univ.filter fun T : Finset (Fin N) =>
          T.card = D - q ∧ IsFace K T) (by simp) fun T => minor (vm (gt (Fin N))) R' T * w T]
        refine Finset.sum_subset (Finset.subset_univ _) fun T _ hT => ?_
        have : w T = 0 := dite_eq_right fun h => hT (by simpa using h)
        rw [this, mul_zero]
    apply hfx
    rw [hfw, hw0]
    simp
  have h2 := transfer R φ ψ ha h1
  -- back to rows indexed by all sets
  have h3 : extRow K a G ∈ Submodule.span E
      (extRow K a '' {R | R.card = D - q ∧ ((∃ v ∈ R, (v : ℕ) ≤ q) ∨
        ∀ v : Fin N, q < (v : ℕ) → (v : ℕ) ≤ D - q → v ∈ R)}) := by
    let L : (ι → E) →ₗ[E] (Finset (Fin N) → E) :=
      { toFun := fun u T => if h : T.card = D - q ∧ IsFace K T then u ⟨T, h⟩ else 0
        map_add' := fun u w => by funext T; simp only [Pi.add_apply]; split_ifs <;> simp
        map_smul' := fun c u => by
          funext T; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
    have hL : ∀ S : Finset (Fin N), S.card = D - q →
        L (fun T => ψ (minor (gm N) S T.1)) = extRow K a S := by
      intro S hS
      funext T
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, extRow]
      rw [map_minor, hψ]
      by_cases h4 : IsFace K T
      · by_cases h5 : T.card = D - q
        · rw [dite_eq_left ⟨h5, h4⟩, ite_eq_left h4]
        · rw [dite_eq_right fun h => h5 h.1, ite_eq_left h4, minor, dite_eq_right (by omega)]
      · rw [dite_eq_right fun h => h4 h.2, ite_eq_right h4]
    have h4 : (fun T : ι => ψ (minor (gm N) G T.1)) ∈
        Submodule.span E (Set.range fun k i => ψ (R k i)) := by rw [h2]; trivial
    have h5 := Submodule.mem_map_of_mem (f := L) h4
    rw [hL G hG, Submodule.map_span] at h5
    refine Submodule.span_mono ?_ h5
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k.1, k.2, (hL k.1 k.2.1).symm⟩
  have hAG : Disjoint (H \ G) G := Finset.sdiff_disjoint
  have hGH : G ⊆ H := Finset.filter_subset _ _
  have h4 := span_union a K h3 (H \ G) hAG
  rw [Finset.sdiff_union_of_subset hGH] at h4
  refine Submodule.span_mono (Set.image_mono ?_) h4
  rintro _ ⟨R', ⟨⟨hR1, hR2⟩, hd⟩, rfl⟩
  constructor
  · simp only
    rw [Finset.card_union_of_disjoint hd, hR1, ← hG, ← Finset.card_union_of_disjoint hAG,
      Finset.sdiff_union_of_subset hGH]
  · have h5 := (lexLt_of (G := G) (R := R') (fun v hv => (Finset.mem_filter.1 hv).2)
      (fun h => hbH (hGH h)) hqb hbs hR2).union hd
    rwa [Finset.sdiff_union_of_subset hGH] at h5

end EmbShift
