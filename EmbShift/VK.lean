module

public import EmbShift.Fan

@[expose] public section

/-! Vanishing of the alternation count on symmetric cycles that carry an odd map to `ℝ ^ D ∖ 0`. -/

namespace EmbShift

variable {F : Type*} [CommRing F] [CharP F 2]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
/-- A coordinate of maximal absolute value, together with its sign. -/
noncomputable def label {D : ℕ} [NeZero D] (w : Fin D → ℝ) : Fin D × Bool :=
  let i := Classical.epsilon (fun i => |w i| = ‖w‖)
  (i, decide (0 < w i))

lemma label_spec {D : ℕ} [NeZero D] (w : Fin D → ℝ) : |w (label w).1| = ‖w‖ := by
  refine Classical.epsilon_spec (p := fun i => |w i| = ‖w‖) ?_
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin D)) (fun i => ‖w i‖)
  refine ⟨i, le_antisymm (norm_le_pi_norm w i) ?_⟩
  rw [← Real.norm_eq_abs, ← hi]
  exact (pi_norm_le_iff_of_nonempty _).2 fun j => Finset.le_sup' (fun i => ‖w i‖) (Finset.mem_univ j)

lemma label_neg {D : ℕ} [NeZero D] {w : Fin D → ℝ} (hw : w ≠ 0) : label (-w) = neg (label w) := by
  have h1 : (label (-w)).1 = (label w).1 := by
    simp only [label]
    congr 1
    funext i
    rw [norm_neg, Pi.neg_apply, abs_neg]
  have h2 : w (label w).1 ≠ 0 := by
    rw [← abs_ne_zero, label_spec]; exact norm_ne_zero_iff.2 hw
  refine Prod.ext h1 ?_
  have e : ∀ v : Fin D → ℝ, (label v).2 = decide (0 < v (label v).1) := fun v => rfl
  rw [e, h1, neg, e, Pi.neg_apply, ← decide_not, decide_eq_decide, Left.neg_pos_iff, not_lt]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h h2⟩

lemma label_true {D : ℕ} [NeZero D] {w : Fin D → ℝ} {i : Fin D} (h : label w = (i, true)) :
    w i = ‖w‖ := by
  have h1 := label_spec w
  have h2 : (label w).2 = decide (0 < w (label w).1) := rfl
  rw [h] at h1 h2
  have : 0 < w i := by simpa using h2.symm
  rw [← h1, abs_of_pos this]

lemma label_false {D : ℕ} [NeZero D] {w : Fin D → ℝ} {i : Fin D} (h : label w = (i, false)) :
    w i = -‖w‖ := by
  have h1 := label_spec w
  have h2 : (label w).2 = decide (0 < w (label w).1) := rfl
  rw [h] at h1 h2
  have : w i ≤ 0 := by simpa using h2.symm
  rw [← h1, abs_of_nonpos this, neg_neg]

theorem vk_abs {D : ℕ} [NeZero D] (T : E →ₗ[ℝ] E) (hT : Function.Involutive T)
    (𝒞 : Set (Set E)) (hconv : ∀ c ∈ 𝒞, Convex ℝ c) (hcpt : IsCompact (⋃₀ 𝒞))
    (g : E → Fin D → ℝ) (hg : ContinuousOn g (⋃₀ 𝒞)) (hodd : ∀ p ∈ ⋃₀ 𝒞, g (T p) = -g p)
    (hnz : ∀ p ∈ ⋃₀ 𝒞, g p ≠ 0) (Vt : Set E) (s : E → Bool) (hs : ∀ p ∈ Vt, s (T p) = !s p)
    (x : List E →₀ F)
    (hx : x ∈ Sup F {l | ((∀ p ∈ l, p ∈ Vt) ∧ ∃ c ∈ 𝒞, ∀ p ∈ l, p ∈ c) ∧ l.length = D + 1})
    (hTx : mp F T x = x) (hdx : d F x = 0) :
    ev (fun l => alt F true (l.map s)) x = 0 := by
  classical
  set U := ⋃₀ 𝒞 with hU
  -- a lower bound for the norm of `g`
  obtain ⟨η, hη, hηg⟩ : ∃ η > 0, ∀ p ∈ U, η ≤ ‖g p‖ := by
    rcases U.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨p, hp, hm⟩ := hcpt.exists_isMinOn h hg.norm
      exact ⟨‖g p‖, norm_pos_iff.2 (hnz p hp), fun q hq => hm hq⟩
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuousOn_iff.1
    (hcpt.uniformContinuousOn_of_continuous hg) η hη
  obtain ⟨Δ, hΔ⟩ := hcpt.isBounded.exists_norm_le
  let Δ' := |Δ| + |Δ|
  have hΔ' : 0 ≤ Δ' := by positivity
  have hdiam : ∀ p ∈ U, ∀ q ∈ U, dist p q ≤ Δ' := fun p hp q hq => by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans
      (add_le_add ((hΔ p hp).trans (le_abs_self _)) ((hΔ q hq).trans (le_abs_self _)))
  have hr1 : 1 - ((D + 1 : ℕ) : ℝ)⁻¹ < 1 := by
    have : 0 < ((D + 1 : ℕ) : ℝ)⁻¹ := by positivity
    linarith
  have hr0 : 0 ≤ 1 - ((D + 1 : ℕ) : ℝ)⁻¹ :=
    sub_nonneg.2 (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.le_add_left 1 D))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (1 - ((D + 1 : ℕ) : ℝ)⁻¹) ^ m * Δ' < δ := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (Δ' + 1) by positivity) hr1
    refine ⟨m, ?_⟩
    rw [lt_div_iff₀ (by positivity)] at hm
    have := pow_nonneg hr0 m
    nlinarith
  let lam : E → Fin D × Bool := fun p => label (g p)
  let G : Set (List E) := {l | (∀ p ∈ l, p ∈ Vt) ∧ ∃ c ∈ 𝒞, ∀ p ∈ l, p ∈ c}
  let B : ℕ → (List E →₀ F) →ₗ[F] F := fun _ => ev (fun l => alt F true (l.map s))
  let C : ℕ → (List E →₀ F) →ₗ[F] F := fun k => ev (fan F) ∘ₗ mp F lam ∘ₗ (Sd F k) ^ m
  have hCa : ∀ k y, C k y = ev (fan F) (mp F lam ((Sd F k)^[m] y)) := by
    intro k y; simp only [C, LinearMap.comp_apply, pow_apply_eq_iterate]
  have hYsup : ∀ k ≤ D + 1, ∀ l ∈ G, l.length = k → ∀ c, ∃ K ∈ 𝒞,
      (Sd F k)^[m] (Finsupp.single l c) ∈
        Sup F (Fine K k ((1 - ((D + 1 : ℕ) : ℝ)⁻¹) ^ m * Δ')) := by
    rintro k hk l ⟨-, c, hc, hl⟩ hlk a
    refine ⟨c, hc, Sd_iter_fine hΔ' k hk (by omega) c (hconv c hc) m _ ?_⟩
    exact Finsupp.single_mem_supported F _ ⟨hlk, hl, fun p hp q hq =>
      hdiam p ⟨c, hc, hl p hp⟩ q ⟨c, hc, hl q hq⟩⟩
  have main := indep (F := F) hT G
    (fun l hl m' hm' => ⟨fun p hp => hl.1 p (hm'.subset hp), by
      obtain ⟨c, hc, h⟩ := hl.2
      exact ⟨c, hc, fun p hp => h p (hm'.subset hp)⟩⟩)
    (fun l hl hne h => by
      obtain ⟨p, l', rfl⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨c, hc, h2⟩ := hl.2
      have hp : p ∈ U := ⟨c, hc, h2 p (by simp)⟩
      have h3 : T p = p := by simpa using (List.cons_eq_cons.1 h).1
      have h4 := hodd p hp
      rw [h3] at h4
      exact hnz p hp (self_eq_neg.1 h4))
    (D + 1) B C ?_ ?_ ?_ (D + 1) le_rfl x hx hTx hdx
  · change B (D + 1) x = 0
    rw [main]
    refine sup_induction (p := fun x => C (D + 1) x = 0) hx (map_zero _)
      (fun x y hx hy => by rw [map_add, hx, hy, add_zero]) ?_
    rintro l ⟨hl, hlen⟩ c
    obtain ⟨K, -, h⟩ := hYsup (D + 1) le_rfl l hl hlen c
    rw [hCa]
    refine sup_induction (p := fun y => ev (fan F) (mp F lam y) = 0) h (by simp)
      (fun x y hx hy => by simp only [map_add, hx, hy, add_zero]) ?_
    rintro l' ⟨h1, -⟩ c'
    rw [mp_single, ev_single, fan_long (by simp [h1]), mul_zero]
  · intro k _ l hl _
    simp only [B, ev_single, one_mul, ev_alt_dl]
    congr 1
    rw [← alt_not, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    simp [hs p (hl.1 p hp)]
  · intro k hk l hl hlen
    obtain ⟨K, hK, h⟩ := hYsup (k + 1) (by omega) l hl hlen 1
    have e : dl F l = d F (Finsupp.single l 1) := by simp
    rw [hCa, hCa, hCa, e, ← d_Sd_iter, ← mp_single, ← mp_Sd_iter]
    generalize (Sd F (k + 1))^[m] (Finsupp.single l 1) = y at h ⊢
    refine sup_induction (p := fun y => ev (fan F) (mp F lam y) + ev (fan F) (mp F lam (mp F T y))
      = ev (fan F) (mp F lam (d F y))) h (by simp)
      (fun x y hx hy => by simp only [map_add] at hx hy ⊢; rw [← hx, ← hy]; abel) ?_
    rintro l' ⟨h1, h2, h3⟩ c
    have hin : ∀ p ∈ l', p ∈ U := fun p hp => ⟨K, hK, h2 p hp⟩
    have hlab : (l'.map T).map lam = (l'.map lam).map neg := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun p hp => ?_
      simp only [Function.comp, lam, hodd p (hin p hp), label_neg (hnz p (hin p hp))]
    rw [d_single, map_smul, map_smul, mp_single, mp_single, mp_single, ev_single, ev_single, hlab,
      mp_dl, fan_dl, smul_eq_mul, mul_add]
    intro i hi hi'
    obtain ⟨p, hp, hpi⟩ := List.mem_map.1 hi
    obtain ⟨q, hq, hqi⟩ := List.mem_map.1 hi'
    have a1 := label_true hpi
    have a2 := label_false hqi
    have a3 := hδg p (hin p hp) q (hin q hq) ((h3 p hp q hq).trans_lt hm)
    have a4 : ‖(g p - g q) i‖ ≤ ‖g p - g q‖ := norm_le_pi_norm _ i
    rw [dist_eq_norm] at a3
    rw [Pi.sub_apply, a1, a2, Real.norm_eq_abs] at a4
    have a5 := hηg p (hin p hp)
    have a6 := hηg q (hin q hq)
    have a7 := le_abs_self (‖g p‖ - -‖g q‖)
    linarith
  · have : (Sd F 0)^[m] (Finsupp.single ([] : List E) (1 : F)) = Finsupp.single [] 1 :=
      Function.iterate_fixed rfl m
    rw [hCa, this, mp_single, ev_single]
    simp [alt, fan_nil]

end EmbShift
