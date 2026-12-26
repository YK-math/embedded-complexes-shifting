module

public import EmbShift.Chain

@[expose] public section

/-! Barycentric subdivision of chains on lists of points of a normed space. -/

namespace EmbShift

variable {F : Type*} [CommRing F] [CharP F 2]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The barycentre of a list of points. -/
noncomputable def bary (l : List E) : E := (l.length : ℝ)⁻¹ • l.sum

/-- Barycentric subdivision; `Sd F n` is meant for lists of length `n`. -/
noncomputable def Sd (F : Type*) [CommRing F] : ℕ → (List E →₀ F) →ₗ[F] (List E →₀ F)
  | 0 => LinearMap.id
  | n + 1 => Finsupp.linearCombination F (fun l => cone F (bary l) (Sd F n (dl F l)))

omit [CharP F 2] in
lemma Sd_succ_single (n : ℕ) (l : List E) (c : F) :
    Sd F (n + 1) (Finsupp.single l c) = c • cone F (bary l) (Sd F n (dl F l)) := by
  simp [Sd]

lemma d_Sd (n : ℕ) : ∀ x : List E →₀ F, d F (Sd F (n + 1) x) = Sd F n (d F x) := by
  induction n with
  | zero =>
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single l c => rw [Sd_succ_single, map_smul, d_cone, d_single, map_smul]; simp [Sd, d_dl]
  | succ n ih =>
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single l c =>
      rw [Sd_succ_single, map_smul, d_cone, ih, d_dl, map_zero, map_zero, add_zero, d_single,
        map_smul]

lemma d_Sd_iter (n m : ℕ) (x : List E →₀ F) :
    d F ((Sd F (n + 1))^[m] x) = (Sd F n)^[m] (d F x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, d_Sd]

omit [CharP F 2] in
lemma mp_Sd (T : E →ₗ[ℝ] E) (n : ℕ) : ∀ x : List E →₀ F,
    mp F T (Sd F n x) = Sd F n (mp F T x) := by
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single l c =>
      have hb : bary (l.map T) = T (bary l) := by simp [bary, map_list_sum]
      rw [mp_single, Sd_succ_single, Sd_succ_single, map_smul, mp_cone, ih, mp_dl, hb]

omit [CharP F 2] in
lemma mp_Sd_iter (T : E →ₗ[ℝ] E) (n m : ℕ) (x : List E →₀ F) :
    mp F T ((Sd F n)^[m] x) = (Sd F n)^[m] (mp F T x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, mp_Sd]

omit [NormedSpace ℝ E] in
lemma sum_norm_le {δ : ℝ} (q : E) (l : List E) (h : ∀ p ∈ l, ‖p - q‖ ≤ δ) :
    ‖(l.map (· - q)).sum‖ ≤ l.length * δ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun p hp => h p (by simp [hp]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc _ ≤ ‖a - q‖ + ‖(l.map (· - q)).sum‖ := norm_add_le _ _
      _ ≤ _ := by linarith

lemma bary_sub (q : E) (l : List E) (hl : l ≠ []) :
    bary l - q = (l.length : ℝ)⁻¹ • (l.map (· - q)).sum := by
  have h : ∀ l : List E, (l.map (· - q)).sum = l.sum - (l.length : ℝ) • q := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [ih, add_smul]; abel
  have h0 : (l.length : ℝ) ≠ 0 := by simpa using hl
  rw [h, smul_sub, smul_smul, inv_mul_cancel₀ h0, one_smul, bary]

lemma dist_bary {δ : ℝ} {n : ℕ} {l : List E} (hl : l.length = n + 1)
    (h : ∀ p ∈ l, ∀ q ∈ l, dist p q ≤ δ) {q : E} (hq : q ∈ l) :
    dist q (bary l) ≤ (1 - ((n + 1 : ℕ) : ℝ)⁻¹) * δ := by
  classical
  have hp := List.perm_cons_erase hq
  have hs : (l.map (· - q)).sum = ((l.erase q).map (· - q)).sum := by
    rw [(hp.map _).sum_eq]; simp
  have hlen : (l.erase q).length = n := by rw [List.length_erase_of_mem hq, hl]; simp
  have h1 := sum_norm_le (δ := δ) q (l.erase q) (fun p hp => by
    rw [← dist_eq_norm]; exact h p (List.mem_of_mem_erase hp) q hq)
  rw [dist_comm, dist_eq_norm, bary_sub q l (List.ne_nil_of_mem hq), hs, norm_smul, hl, norm_inv,
    Real.norm_natCast]
  rw [hlen] at h1
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  calc _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * (n * δ) := by gcongr
    _ = _ := by push_cast at hpos ⊢; field_simp; ring

lemma bary_mem {l : List E} (hl : l ≠ []) : bary l ∈ convexHull ℝ {p | p ∈ l} := by
  have h0 : (l.length : ℝ) ≠ 0 := by simpa using hl
  have key : ∀ (C : Set E), Convex ℝ C → ∀ l : List E, l ≠ [] → (∀ p ∈ l, p ∈ C) → bary l ∈ C := by
    intro C hC l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro _ h
      by_cases hl : l = []
      · subst hl; simpa [bary] using h a (by simp)
      · have h1 := ih hl (fun p hp => h p (by simp [hp]))
        have h0 : (0 : ℝ) < l.length := by
          have := List.length_pos_iff.2 hl; exact_mod_cast this
        have := hC (h a (by simp)) h1 (a := ((l.length : ℝ) + 1)⁻¹)
          (b := ((l.length : ℝ) + 1)⁻¹ * l.length) (by positivity) (by positivity) (by field_simp; ring)
        convert this using 1
        simp only [bary, List.length_cons, List.sum_cons, smul_add, smul_smul]
        push_cast
        congr 2
        field_simp
  exact key _ (convex_convexHull ℝ _) l hl (fun p hp => subset_convexHull ℝ _ hp)

/-- Lists of length `n` in a convex set, with diameter at most `δ`. -/
def Fine (C : Set E) (n : ℕ) (δ : ℝ) : Set (List E) :=
  {l | l.length = n ∧ (∀ p ∈ l, p ∈ C) ∧ ∀ p ∈ l, ∀ q ∈ l, dist p q ≤ δ}

omit [CharP F 2] in
lemma Sd_fine {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) (hn : n ≤ N) :
    ∀ (C : Set E), Convex ℝ C → ∀ x ∈ Sup F (Fine C n δ),
    Sd F n x ∈ Sup F (Fine C n ((1 - (N : ℝ)⁻¹) * δ)) := by
  induction n with
  | zero =>
    intro C hC x hx
    refine Finsupp.supported_mono ?_ hx
    rintro l ⟨h1, h2, h3⟩
    have : l = [] := List.length_eq_zero_iff.1 h1
    subst this
    exact ⟨rfl, by simp, by simp⟩
  | succ n ih =>
    intro C hC x hx
    refine sup_map (Sd F (n + 1)) ?_ hx
    rintro l ⟨h1, h2, h3⟩
    have hne : l ≠ [] := by rintro rfl; simp at h1
    rw [Sd_succ_single, one_smul]
    have hsub : convexHull ℝ {p | p ∈ l} ⊆ C := convexHull_min (fun p hp => h2 p hp) hC
    have h4 : dl F l ∈ Sup F (Fine (convexHull ℝ {p | p ∈ l}) n δ) := by
      refine Finsupp.supported_mono ?_ (dl_sup l)
      rintro m ⟨hm1, hm2⟩
      exact ⟨by omega, fun p hp => subset_convexHull ℝ _ (hm2.subset hp),
        fun p hp q hq => h3 p (hm2.subset hp) q (hm2.subset hq)⟩
    refine sup_map (cone F (bary l)) ?_ (ih (by omega) _ (convex_convexHull ℝ _) _ h4)
    rintro m ⟨hm1, hm2, hm3⟩
    rw [cone_single]
    refine Finsupp.single_mem_supported F _ ?_
    have hcoef : (1 - ((n + 1 : ℕ) : ℝ)⁻¹) * δ ≤ (1 - (N : ℝ)⁻¹) * δ := by
      have : (N : ℝ)⁻¹ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by
        apply inv_anti₀ (by positivity); exact_mod_cast hn
      gcongr
    have hball : ∀ q ∈ m, dist q (bary l) ≤ (1 - (N : ℝ)⁻¹) * δ := by
      intro q hq
      have : convexHull ℝ {p | p ∈ l} ⊆
          Metric.closedBall (bary l) ((1 - ((n + 1 : ℕ) : ℝ)⁻¹) * δ) :=
        convexHull_min (fun p hp => dist_bary h1 h3 hp) (convex_closedBall _ _)
      exact (this (hm2 q hq)).trans hcoef
    have h0 : 0 ≤ (1 - (N : ℝ)⁻¹) * δ := by
      refine mul_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ ?_)) hδ
      exact_mod_cast (by omega : 1 ≤ N)
    refine ⟨by simp [hm1], ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hsub (bary_mem hne)
      · exact hsub (hm2 p hp)
    · intro p hp q hq
      rcases List.mem_cons.1 hp with rfl | hp <;> rcases List.mem_cons.1 hq with rfl | hq
      · simpa using h0
      · rw [dist_comm]; exact hball q hq
      · exact hball p hp
      · exact hm3 p hp q hq

omit [CharP F 2] in
lemma Sd_iter_fine {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) (hn : n ≤ N) (hN : 1 ≤ N)
    (C : Set E) (hC : Convex ℝ C) (m : ℕ) (x : List E →₀ F) (hx : x ∈ Sup F (Fine C n δ)) :
    (Sd F n)^[m] x ∈ Sup F (Fine C n ((1 - (N : ℝ)⁻¹) ^ m * δ)) := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    refine Sd_fine (mul_nonneg (pow_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ ?_)) _) hδ)
      n hn C hC _ ih
    exact_mod_cast hN

end EmbShift
