module

public import EmbShift.Lef
public import EmbShift.Ext

@[expose] public section

/-! Symmetric algebraic shifting. -/

namespace EmbShift

open MvPolynomial

variable {N : ℕ}

section Ring
variable {E : Type*} [CommRing E] (a : Matrix (Fin N) (Fin N) E)

lemma linMon_add (m m' : ℕ →₀ ℕ) : linMon a (m + m') = linMon a m * linMon a m' :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

lemma linMon_single (i k : ℕ) : linMon a (Finsupp.single i k) = linForm a i ^ k :=
  Finsupp.prod_single_index (pow_zero _)

lemma linForm_hom (i : ℕ) : (linForm a i).IsHomogeneous 1 := by
  rw [linForm]
  split_ifs with h
  · exact IsHomogeneous.sum _ _ _ fun v _ => by
      simpa using (isHomogeneous_C (Fin N) (a ⟨i, h⟩ v)).mul (isHomogeneous_X E v)
  · exact isHomogeneous_zero _ _ _

lemma linMon_hom (m : ℕ →₀ ℕ) : (linMon a m).IsHomogeneous m.degree := by
  have := IsHomogeneous.prod m.support (fun i => linForm a i ^ m i) (fun i => 1 * m i)
    fun i _ => (linForm_hom a i).pow (m i)
  simp only [one_mul] at this
  exact this

lemma map_linMon {B : Type*} [CommRing B] (φ : E →+* B) (m : ℕ →₀ ℕ) :
    MvPolynomial.map φ (linMon a m) = linMon (φ.mapMatrix a) m := by
  have h : ∀ i, MvPolynomial.map φ (linForm a i) = linForm (φ.mapMatrix a) i := by
    intro i
    unfold linForm
    split_ifs
    · rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_C, map_X]; rfl
    · exact map_zero _
  rw [linMon, linMon, Finsupp.prod, Finsupp.prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, h]

variable {V : Type*} [Fintype V] [LinearOrder V] (K : PreAbstractSimplicialComplex V)

omit [Fintype V] in
lemma prod_X_eq (S : Finset V) : ∃ m : V →₀ ℕ, m.support ⊆ S ∧ (∀ v ∈ S, m v = 1) ∧
    ∏ v ∈ S, (X v : MvPolynomial V E) = monomial m 1 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | insert x S hx ih =>
    obtain ⟨m, h1, h2, h3⟩ := ih
    have hma : m x = 0 := Finsupp.notMem_support_iff.1 fun h => hx (h1 h)
    refine ⟨Finsupp.single x 1 + m, ?_, ?_, ?_⟩
    · intro v hv
      by_cases hvx : v = x
      · subst hvx; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (h1 ?_)
        simpa [Finsupp.single_apply, Ne.symm hvx] using hv
    · intro v hv
      by_cases hv' : v = x
      · subst hv'; simp [hma]
      · simp [Ne.symm hv', h2 v (Finset.mem_of_mem_insert_of_ne hv hv')]
    · rw [Finset.prod_insert hx, h3, X, monomial_mul_monomial, one_mul]

omit [Fintype V] in
lemma monomial_mem_sr {m : V →₀ ℕ} (h : ¬ IsFace K m.support) (c : E) :
    monomial m c ∈ srIdeal E K := by
  obtain ⟨m0, h1, h2, h3⟩ := prod_X_eq (E := E) m.support
  have hle : m0 ≤ m := by
    intro v
    by_cases hv : v ∈ m.support
    · rw [h2 v hv]; exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hv)
    · rw [Finsupp.notMem_support_iff.1 fun h => hv (h1 h)]; exact Nat.zero_le _
  have : monomial m c = monomial (m - m0) c * ∏ v ∈ m.support, X v := by
    rw [h3, monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hle]
  rw [this]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, h, rfl⟩)

omit [Fintype V] in
lemma coeff_sr {f : MvPolynomial V E} (hf : f ∈ srIdeal E K) {m : V →₀ ℕ}
    (hm : IsFace K m.support) : f.coeff m = 0 := by
  rw [srIdeal] at hf
  induction hf using Submodule.span_induction generalizing m with
  | zero => simp
  | add x y _ _ hx hy => simp [hx hm, hy hm]
  | mem x hx =>
    obtain ⟨S, hS, rfl⟩ := hx
    obtain ⟨m0, h1, h2, h3⟩ := prod_X_eq (E := E) S
    rw [h3, coeff_monomial, ite_eq_right]
    rintro rfl
    refine hS (Fc_down K _ _ ?_ hm)
    intro v hv
    rw [Finsupp.mem_support_iff, h2 v hv]; exact one_ne_zero
  | smul r x _ hx =>
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [hx, mul_zero]
    refine Fc_down K _ _ ?_ hm
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp]
    intro v hv
    simp only [Finsupp.mem_support_iff, add_apply] at hv ⊢
    omega

omit [Fintype V] in
lemma mem_sr_of_coeff {f : MvPolynomial V E} {s : ℕ} (hf : f.IsHomogeneous s)
    (h : ∀ m : V →₀ ℕ, m.degree = s → IsFace K m.support → f.coeff m = 0) : f ∈ srIdeal E K := by
  rw [f.as_sum]
  refine Ideal.sum_mem _ fun m hm => ?_
  refine monomial_mem_sr K (fun hF => mem_support_iff.1 hm (h m ?_ hF)) _
  have h2 := hf (mem_support_iff.1 hm)
  rw [← h2, Finsupp.degree_eq_weight_one]; rfl

end Ring

section CharTwo
variable {F : Type*} [Field F] {t : Fin N → F}

/-- The span of the monomials of degree `n` in the `y_i`. -/
noncomputable def Yn (t : Fin N → F) (n : ℕ) : Submodule F (MvPolynomial (Fin N) F) :=
  Submodule.span F (linMon (vm t) '' {m | m.degree = n})

lemma Yn_mul {n k : ℕ} {f g : MvPolynomial (Fin N) F} (hf : f ∈ Yn t n) (hg : g ∈ Yn t k) :
    f * g ∈ Yn t (n + k) := by
  have h := Submodule.mul_mem_mul hf hg
  rw [Yn, Yn, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨m, hm, rfl⟩, _, ⟨m', hm', rfl⟩, rfl⟩
  exact ⟨m + m', by simp only [Set.mem_ofPred_eq] at hm hm' ⊢; rw [map_add, hm, hm'], linMon_add _ _ _⟩

lemma X_mem_Yn (ht : Function.Injective t) (v : Fin N) : X v ∈ Yn t 1 := by
  let p := Lagrange.basis Finset.univ t v
  have hp : p.natDegree < N := by
    have := Lagrange.natDegree_basis (s := Finset.univ) (v := t) (ht.injOn) (Finset.mem_univ v)
    have hv := v.2
    change (Lagrange.basis Finset.univ t v).natDegree < N
    rw [this, Finset.card_univ, Fintype.card_fin]; omega
  have h1 : (X v : MvPolynomial (Fin N) F) =
      ∑ i ∈ Finset.range N, p.coeff i • linForm (vm t) i := by
    have h2 : ∀ i ∈ Finset.range N, p.coeff i • linForm (vm t) i =
        ∑ u, C (p.coeff i * t u ^ i) * X u := by
      intro i hi
      rw [linForm, dite_eq_left (Finset.mem_range.1 hi), Finset.smul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [smul_eq_C_mul, ← mul_assoc, ← C_mul]; rfl
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    have h3 : ∀ u, ∑ i ∈ Finset.range N, C (p.coeff i * t u ^ i) * X u =
        C (p.eval (t u)) * (X u : MvPolynomial (Fin N) F) := by
      intro u
      rw [Polynomial.eval_eq_sum_range' hp, map_sum, Finset.sum_mul]
    simp only [h3]
    rw [Finset.sum_eq_single v]
    · rw [Lagrange.eval_basis_self ht.injOn (Finset.mem_univ v), C_1, one_mul]
    · intro u _ hu
      rw [Lagrange.eval_basis_of_ne hu.symm (Finset.mem_univ u), C_0, zero_mul]
    · intro h; simp at h
  rw [h1]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨Finsupp.single i 1, Finsupp.degree_single _ _, by rw [linMon_single, pow_one]⟩

lemma hom_mem_Yn (ht : Function.Injective t) {n : ℕ} {f : MvPolynomial (Fin N) F}
    (hf : f.IsHomogeneous n) : f ∈ Yn t n := by
  have h1 : (1 : MvPolynomial (Fin N) F) ∈ Yn t 0 :=
    Submodule.subset_span ⟨0, by simp, by simp [linMon]⟩
  have h2 : ∀ (v : Fin N) (k : ℕ), (X v : MvPolynomial (Fin N) F) ^ k ∈ Yn t k := by
    intro v k
    induction k with
    | zero => rw [pow_zero]; exact h1
    | succ k ih => rw [pow_succ]; exact Yn_mul ih (X_mem_Yn ht v)
  have h3 : ∀ m : Fin N →₀ ℕ, (monomial m (1 : F)) ∈ Yn t m.degree := by
    intro m
    induction m using Finsupp.induction_linear with
    | zero => simpa using h1
    | add x y hx hy =>
      have := Yn_mul hx hy
      rwa [monomial_mul_monomial, one_mul, ← map_add] at this
    | single v k =>
      rw [Finsupp.degree_single, ← X_pow_eq_monomial]; exact h2 v k
  rw [f.as_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have h4 : monomial m (f.coeff m) = f.coeff m • monomial m (1 : F) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have h5 := hf (mem_support_iff.1 hm)
  rw [h4]
  refine Submodule.smul_mem _ _ ?_
  have := h3 m
  rwa [show m.degree = n by rw [← h5, Finsupp.degree_eq_weight_one]; rfl] at this

/-- The exponents of degree `s` that contain a parameter or a high power of the Lefschetz
element. -/
def early (D s : ℕ) : Set (ℕ →₀ ℕ) :=
  {m | m.degree = s ∧ ((∃ i < D, m i ≠ 0) ∨ 2 * s - D ≤ m D)}

lemma sym_detect [CharP F 2] (ht : TI t) {K : PreAbstractSimplicialComplex (Fin N)} {D s : ℕ}
    (hE : Emb (IsFace K) D) (hDs : D < 2 * s) (hs : s ≤ D) (hN : D < N)
    {f : MvPolynomial (Fin N) F} (hf : f.IsHomogeneous s) :
    f ∈ Submodule.span F (linMon (vm t) '' early D s) ⊔ (srIdeal F K).restrictScalars F := by
  by_contra hne
  obtain ⟨Φ, hΦf, hΦ⟩ := Submodule.exists_le_ker_of_notMem hne
  have h1 : ∀ m ∈ early D s, Φ (linMon (vm t) m) = 0 := fun m hm =>
    hΦ (Submodule.mem_sup_left (Submodule.subset_span ⟨m, hm, rfl⟩))
  have h2 : ∀ g ∈ srIdeal F K, Φ g = 0 := fun g hg => hΦ (Submodule.mem_sup_right hg)
  have hy : ∀ i < N, yy t i = linForm (vm t) i := by
    intro i hi
    rw [linForm, dite_eq_left hi]; rfl
  have h3 : ∀ (c : ℕ →₀ ℕ) (n : ℕ), (∀ m : ℕ →₀ ℕ, m.degree = n → c + m ∈ early D s) →
      ∀ g : MvPolynomial (Fin N) F, g.IsHomogeneous n → Φ (linMon (vm t) c * g) = 0 := by
    intro c n hc g hg
    have hg' := hom_mem_Yn ht.inj hg
    clear hg
    rw [Yn] at hg'
    induction hg' using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [mul_smul_comm, map_smul, hx, smul_zero]
    | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      rw [← linMon_add]; exact h1 _ (hc m hm)
  refine hΦf (lef_dual t ht (isFace_down K) hE hDs hs Φ
    (fun m hm => h2 _ (monomial_mem_sr K hm 1)) ?_ ?_ f hf)
  · intro i hi g hg
    have := h3 (Finsupp.single i 1) (s - 1) (fun m hm => ⟨?_, Or.inl ⟨i, hi, ?_⟩⟩) g hg
    · rwa [linMon_single, pow_one, ← hy i (by omega)] at this
    · rw [map_add, Finsupp.degree_single, hm]; omega
    · simp
  · intro g hg
    have := h3 (Finsupp.single D (2 * s - D)) (D - s) (fun m hm => ⟨?_, Or.inr ?_⟩) g hg
    · rwa [linMon_single, ← hy D hN] at this
    · rw [map_add, Finsupp.degree_single, hm]; omega
    · simp

end CharTwo

section Expo

lemma expo_apply (S : Finset (Fin N)) (i : ℕ) :
    expo S i = (S.filter fun v : Fin N => (v : ℕ) + (S.filter (v < ·)).card = i).card := by
  rw [expo, sum_apply, Finset.card_filter]
  exact Finset.sum_congr rfl fun v _ => by
    rw [Finsupp.single_apply]; simp only [eq_comm]

lemma expo_degree (S : Finset (Fin N)) : (expo S).degree = S.card := by
  rw [expo, map_sum]; simp

/-- The index attached to an element of `G ⊆ (q, N)`, `|G| = D - q`, is at least `D`; if it is `D`,
then all integers between `q` and the element belong to `G`. -/
lemma index_ge {D q : ℕ} {G : Finset (Fin N)} (hG : ∀ v ∈ G, q < (v : ℕ)) (hc : G.card = D - q)
    (hq : q ≤ D) {b : Fin N} (hb : b ∉ G) (hqb : q < (b : ℕ)) {v : Fin N} (hv : v ∈ G) :
    D ≤ v + (G.filter (v < ·)).card ∧ (v + (G.filter (v < ·)).card = D → (v : ℕ) < b) := by
  have h1 : (G.filter (· < v)).card + (G.filter (v < ·)).card + 1 = D - q := by
    rw [← hc, ← Finset.card_erase_add_one hv, ← Finset.card_union_of_disjoint]
    · congr 2
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (h | h)
        · exact ⟨h.2.ne, h.1⟩
        · exact ⟨h.2.ne', h.1⟩
      · rintro ⟨h, h'⟩
        rcases lt_or_gt_of_ne h with h | h
        · exact Or.inl ⟨h', h⟩
        · exact Or.inr ⟨h', h⟩
    · refine Finset.disjoint_left.2 fun x h h' => ?_
      exact lt_asymm (Finset.mem_filter.1 h).2 (Finset.mem_filter.1 h').2
  have hqv := hG v hv
  have h2 : (G.filter (· < v)).card ≤ (Finset.Ioo q (v : ℕ)).card := by
    refine Finset.card_le_card_of_injOn (Fin.val : Fin N → ℕ) (fun x hx => ?_) Fin.val_injective.injOn
    have hx := Finset.mem_filter.1 hx
    simpa using ⟨hG x hx.1, hx.2⟩
  rw [Nat.card_Ioo] at h2
  refine ⟨by omega, fun he => ?_⟩
  by_contra hlt
  have hne : (b : ℕ) ≠ v := fun h => hb (by rwa [Fin.ext h])
  have h3 : (G.filter (· < v)).card ≤ ((Finset.Ioo q (v : ℕ)).erase b).card := by
    refine Finset.card_le_card_of_injOn (Fin.val : Fin N → ℕ) (fun x hx => ?_) Fin.val_injective.injOn
    have hx := Finset.mem_filter.1 hx
    have : (x : ℕ) ≠ b := fun h => hb (by rw [← Fin.ext h]; exact hx.1)
    simpa [this] using ⟨hG x hx.1, hx.2⟩
  rw [Finset.card_erase_of_mem (by simp; omega), Nat.card_Ioo] at h3
  omega

lemma expLt_of_early {D q : ℕ} {G : Finset (Fin N)} (hG : ∀ v ∈ G, q < (v : ℕ))
    (hc : G.card = D - q) {b : Fin N} (hb : b ∉ G) (hqb : q < (b : ℕ)) (hbs : (b : ℕ) ≤ D - q)
    {m : ℕ →₀ ℕ} (hm : m ∈ early D (D - q)) : ExpLt m (expo G) := by
  classical
  have h0 : ∀ i < D, expo G i = 0 := by
    intro i hi
    rw [expo_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv he
    have := (index_ge hG hc (by omega) hb hqb hv).1
    omega
  have h1 : expo G D < 2 * (D - q) - D := by
    rw [expo_apply]
    have : (G.filter fun v : Fin N => (v : ℕ) + (G.filter (v < ·)).card = D).card ≤
        (Finset.Ioo q (b : ℕ)).card := by
      refine Finset.card_le_card_of_injOn (Fin.val : Fin N → ℕ) (fun x hx => ?_) Fin.val_injective.injOn
      have hx := Finset.mem_filter.1 hx
      simpa using ⟨hG x hx.1, (index_ge hG hc (by omega) hb hqb hx.1).2 hx.2⟩
    rw [Nat.card_Ioo] at this
    omega
  by_cases h : ∃ i, i < D ∧ m i ≠ 0
  · refine ⟨Nat.find h, ?_, fun j hj => ?_⟩
    · rw [h0 _ (Nat.find_spec h).1]; exact Nat.pos_of_ne_zero (Nat.find_spec h).2
    · have hD := hj.trans (Nat.find_spec h).1
      have := Nat.find_min h hj
      rw [h0 j hD]; by_contra h2; exact this ⟨hD, h2⟩
  · push Not at h
    refine ⟨D, ?_, fun j hj => by rw [h0 j hj, h j hj]⟩
    rcases hm.2 with ⟨i, hi, hi'⟩ | h2
    · exact absurd (h i hi) hi'
    · omega

lemma ExpLt.add {m' m : ℕ →₀ ℕ} (h : ExpLt m' m) (c : ℕ →₀ ℕ) : ExpLt (m' + c) (m + c) := by
  obtain ⟨i, h1, h2⟩ := h
  exact ⟨i, by simpa using h1, fun j hj => by simp [h2 j hj]⟩

lemma expo_split (q : ℕ) (H : Finset (Fin N)) :
    ∃ c, expo H = expo (H.filter fun v : Fin N => q < (v : ℕ)) + c := by
  refine ⟨∑ v ∈ H \ H.filter fun v : Fin N => q < (v : ℕ),
    Finsupp.single ((v : ℕ) + (H.filter (v < ·)).card) 1, ?_⟩
  rw [expo, ← Finset.sum_sdiff (Finset.filter_subset (fun v : Fin N => q < (v : ℕ)) H), add_comm]
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv := (Finset.mem_filter.1 hv).2
  congr 3
  ext w
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    have : (v : ℕ) < w := h2
    exact ⟨⟨h1, by omega⟩, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.1, h2⟩

end Expo

/-- Symmetric shifting of a complex embedded in a sphere. -/
theorem symShift_subset {K : PreAbstractSimplicialComplex (Fin N)} {D : ℕ}
    (hE : Emb (IsFace K) D) {E : Type*} [Field E] (a : Matrix (Fin N) (Fin N) E)
    (ha : Function.Injective (MvPolynomial.eval₂Hom (Int.castRingHom E)
      fun p : Fin N × Fin N => a p.1 p.2)) :
    symShift K a ⊆ cyc D N := by
  classical
  rintro H ⟨⟨T, hT, hHT⟩, hH⟩
  by_contra hcyc
  refine hH ?_
  have hHD : H.card ≤ D := hHT.trans (dim_le (isFace_down K) hE hT)
  obtain ⟨q, b, hDN, hG, hqb, hbs, hbH⟩ := exists_of_notMem_cyc hHD hcyc
  obtain ⟨c, hc⟩ := expo_split q H
  set G := H.filter fun v : Fin N => q < (v : ℕ) with hGdef
  let κ := early D (D - q)
  let ι := {m : Fin N →₀ ℕ // m.degree = D - q ∧ IsFace K m.support}
  have : Finite ι := by
    have h : Set.Finite {m : Fin N →₀ ℕ | m.degree = D - q ∧ IsFace K m.support} :=
      Set.Finite.subset (Finsupp.finite_of_degree_le (σ := Fin N) (D - q)) fun m hm => hm.1.le
    exact h.to_subtype
  have : Fintype ι := Fintype.ofFinite ι
  let R : κ → ι → MvPolynomial (Fin N × Fin N) ℤ := fun k i => (linMon (gm N) k.1).coeff i.1
  let φ : MvPolynomial (Fin N × Fin N) ℤ →+* GF (Fin N) :=
    MvPolynomial.eval₂Hom (Int.castRingHom _) fun p => vm (gt (Fin N)) p.1 p.2
  let ψ : MvPolynomial (Fin N × Fin N) ℤ →+* E :=
    MvPolynomial.eval₂Hom (Int.castRingHom E) fun p => a p.1 p.2
  have hφ : φ.mapMatrix (gm N) = vm (gt (Fin N)) := by
    ext i j; simp [φ, gm]
  have hψ : ψ.mapMatrix (gm N) = a := by
    ext i j; simp [ψ, gm]
  have h1 : Submodule.span (GF (Fin N)) (Set.range fun k i => φ (R k i)) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun x => ?_
    let L : MvPolynomial (Fin N) (GF (Fin N)) →ₗ[GF (Fin N)] (ι → GF (Fin N)) :=
      LinearMap.pi fun i => lcoeff _ i.1
    let f : MvPolynomial (Fin N) (GF (Fin N)) := ∑ i : ι, monomial i.1 (x i)
    have hf : f.IsHomogeneous (D - q) :=
      IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_monomial _ i.2.1
    have hLf : L f = x := by
      funext i
      change f.coeff i.1 = x i
      simp only [f, coeff_sum, coeff_monomial]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; have hj := fun h => hj (Subtype.ext h)
        simp [Ne.symm hj]
      · intro h; simp at h
    have h2 := sym_detect TI_gt hE (s := D - q) (by omega) (by omega) hDN hf
    obtain ⟨g, hg, r, hr, hgr⟩ := Submodule.mem_sup.1 h2
    have h3 : L r = 0 := by funext i; exact coeff_sr K hr i.2.2
    rw [← hLf, ← hgr, map_add, h3, add_zero]
    have h4 := Submodule.mem_map_of_mem (f := L) hg
    rw [Submodule.map_span] at h4
    refine Submodule.span_mono ?_ h4
    rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    refine ⟨⟨m, hm⟩, ?_⟩
    funext i
    change φ ((linMon (gm N) m).coeff i.1) = (linMon (vm (gt (Fin N))) m).coeff i.1
    rw [← hφ, ← map_linMon, coeff_map]
  have h2 := transfer R φ ψ ha h1
  have h3 : linMon a (expo G) ∈ Submodule.span E (linMon a '' early D (D - q)) ⊔
      (srIdeal E K).restrictScalars E := by
    let L : MvPolynomial (Fin N) E →ₗ[E] (ι → E) := LinearMap.pi fun i => lcoeff _ i.1
    have h4 : L (linMon a (expo G)) ∈ Submodule.span E (Set.range fun k i => ψ (R k i)) := by
      rw [h2]; trivial
    have h5 : (Set.range fun k i => ψ (R k i)) = L '' (linMon a '' early D (D - q)) := by
      have h6 : ∀ m, (fun i : ι => ψ ((linMon (gm N) m).coeff i.1)) = L (linMon a m) := by
        intro m
        funext i
        change ψ ((linMon (gm N) m).coeff i.1) = (linMon a m).coeff i.1
        rw [← hψ, ← map_linMon, coeff_map]
      ext u
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨_, ⟨k.1, k.2, rfl⟩, (h6 k.1).symm⟩
      · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩; exact ⟨⟨m, hm⟩, h6 m⟩
    rw [h5, ← Submodule.map_span] at h4
    obtain ⟨g, hg, hgL⟩ := h4
    have hgh : g.IsHomogeneous (D - q) := by
      have : Submodule.span E (linMon a '' early D (D - q)) ≤
          homogeneousSubmodule (Fin N) E (D - q) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨m, hm, rfl⟩
        have := linMon_hom a m
        rw [hm.1] at this
        exact this
      exact this hg
    have hGh : (linMon a (expo G)).IsHomogeneous (D - q) := by
      have := linMon_hom a (expo G)
      rwa [expo_degree, hG] at this
    refine Submodule.mem_sup.2 ⟨g, hg, linMon a (expo G) - g, ?_, by ring⟩
    refine mem_sr_of_coeff K (hGh.sub hgh) fun m hm1 hm2 => ?_
    have := congrFun hgL ⟨m, hm1, hm2⟩
    change g.coeff m = (linMon a (expo G)).coeff m at this
    simp [this]
  obtain ⟨g, hg, r, hr, hgr⟩ := Submodule.mem_sup.1 h3
  rw [hc, linMon_add, ← hgr, add_mul]
  refine Submodule.add_mem_sup ?_ (Ideal.mul_mem_right _ _ hr)
  have h4 := Submodule.mem_map_of_mem (f := LinearMap.mulRight E (linMon a c)) hg
  rw [Submodule.map_span] at h4
  refine Submodule.span_mono ?_ h4
  rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
  refine ⟨m + c, ⟨?_, ?_⟩, linMon_add a m c⟩
  · have h5 := expo_degree H
    rw [hc, map_add, expo_degree, hG] at h5
    rw [map_add, hm.1, h5]
  · exact (expLt_of_early (fun v hv => (Finset.mem_filter.1 hv).2) hG
      (fun h => hbH (Finset.filter_subset _ _ h)) hqb hbs hm).add c

end EmbShift
