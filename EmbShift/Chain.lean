module

public import Mathlib

@[expose] public section

/-! Chains on lists of points, in characteristic two. -/

namespace EmbShift

variable {F : Type*} [CommRing F] [CharP F 2] {α β : Type*}

omit [CharP F 2] in
/-- In a module over a ring of characteristic two, `x + x = 0`. -/
lemma add_self_mod [CharP F 2] {M : Type*} [AddCommGroup M] [Module F M] (x : M) : x + x = 0 := by
  have h : (2 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 2
  rw [← two_smul F x, h, zero_smul]

/-- `alt b l` is `1` if `l` is alternating and starts with `b` (or is empty), and `0` otherwise. -/
def alt (F : Type*) [CommRing F] : Bool → List Bool → F
  | _, [] => 1
  | b, x :: l => if x = b then alt F (!b) l else 0

/-- Prepending a point. -/
noncomputable def cone (F : Type*) [CommRing F] (a : α) : (List α →₀ F) →ₗ[F] (List α →₀ F) :=
  Finsupp.lmapDomain F F (List.cons a)

/-- The boundary of a list. -/
noncomputable def dl (F : Type*) [CommRing F] : List α → (List α →₀ F)
  | [] => 0
  | a :: l => Finsupp.single l 1 + cone F a (dl F l)

/-- The boundary operator. -/
noncomputable def d (F : Type*) [CommRing F] : (List α →₀ F) →ₗ[F] (List α →₀ F) :=
  Finsupp.linearCombination F (dl F)

omit [CharP F 2] in
@[simp] lemma d_single (l : List α) (c : F) : d F (Finsupp.single l c) = c • dl F l := by
  simp [d]

omit [CharP F 2] in
@[simp] lemma cone_single (a : α) (l : List α) (c : F) :
    cone F a (Finsupp.single l c) = Finsupp.single (a :: l) c := by
  simp [cone]

omit [CharP F 2] in
lemma d_cone (a : α) (x : List α →₀ F) : d F (cone F a x) = x + cone F a (d F x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single l c => simp [dl, smul_add]

lemma d_dl (l : List α) : d F (dl F l) = 0 := by
  induction l with
  | nil => simp [dl]
  | cons a l ih => simp [dl, d_cone, ih, add_self_mod (F := F)]

lemma d_d (x : List α →₀ F) : d F (d F x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single l c => simp [d_dl]

/-- The chain map induced by a map of points. -/
noncomputable def mp (F : Type*) [CommRing F] (f : α → β) : (List α →₀ F) →ₗ[F] (List β →₀ F) :=
  Finsupp.lmapDomain F F (List.map f)

omit [CharP F 2] in
@[simp] lemma mp_single (f : α → β) (l : List α) (c : F) :
    mp F f (Finsupp.single l c) = Finsupp.single (l.map f) c := by
  simp [mp]

omit [CharP F 2] in
lemma mp_cone (f : α → β) (a : α) (x : List α →₀ F) :
    mp F f (cone F a x) = cone F (f a) (mp F f x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single l c => simp

omit [CharP F 2] in
lemma mp_dl (f : α → β) (l : List α) : mp F f (dl F l) = dl F (l.map f) := by
  induction l with
  | nil => simp [dl]
  | cons a l ih => simp [dl, mp_cone, ih]

omit [CharP F 2] in
lemma mp_d (f : α → β) (x : List α →₀ F) : mp F f (d F x) = d F (mp F f x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single l c => simp [mp_dl]

/-- The linear extension of a function on lists. -/
noncomputable def ev (φ : List α → F) : (List α →₀ F) →ₗ[F] F := Finsupp.linearCombination F φ

omit [CharP F 2] in
@[simp] lemma ev_single (φ : List α → F) (l : List α) (c : F) :
    ev φ (Finsupp.single l c) = c * φ l := by
  simp [ev]

omit [CharP F 2] in
lemma ev_alt_cone (s : α → Bool) (b : Bool) (a : α) (x : List α →₀ F) :
    ev (fun l => alt F b (l.map s)) (cone F a x) =
      if s a = b then ev (fun l => alt F (!b) (l.map s)) x else 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; split_ifs <;> simp
  | single l c => simp only [cone_single, ev_single, List.map_cons, alt]; split_ifs <;> simp

/-- The coboundary of the alternation cochain. -/
lemma ev_alt_dl (s : α → Bool) (l : List α) : ∀ b : Bool,
    ev (fun l => alt F b (l.map s)) (dl F l) = alt F b (l.map s) + alt F (!b) (l.map s) := by
  have two : ∀ x : F, x + x = 0 := CharTwo.add_self_eq_zero
  induction l with
  | nil => intro b; simp [dl, alt, two]
  | cons a l ih =>
    intro b
    simp only [dl, map_add, ev_single, one_mul, ev_alt_cone, ih, List.map_cons, alt, Bool.not_not]
    cases s a <;> cases b <;> simp <;> linear_combination two _

/-- Membership in the span of a set of lists. -/
abbrev Sup (F : Type*) [CommRing F] (G : Set (List α)) : Submodule F (List α →₀ F) :=
  Finsupp.supported F F G

omit [CharP F 2] in
lemma sup_induction {G : Set (List α)} {p : (List α →₀ F) → Prop} {x : List α →₀ F}
    (hx : x ∈ Sup F G) (h0 : p 0) (ha : ∀ x y, p x → p y → p (x + y))
    (hs : ∀ l ∈ G, ∀ c, p (Finsupp.single l c)) : p x := by
  classical
  rw [← Finsupp.sum_single x]
  exact Finset.sum_induction _ p ha h0 (fun l hl => hs l (hx hl) _)

omit [CharP F 2] in
lemma sup_map {G : Set (List α)} {H : Set (List β)} (A : (List α →₀ F) →ₗ[F] (List β →₀ F))
    (h : ∀ l ∈ G, A (Finsupp.single l 1) ∈ Sup F H) {x : List α →₀ F} (hx : x ∈ Sup F G) :
    A x ∈ Sup F H := by
  refine sup_induction (p := fun x => A x ∈ Sup F H) hx (by simp)
    (fun x y hx hy => by rw [map_add]; exact add_mem hx hy) ?_
  intro l hl c
  have : Finsupp.single l c = c • Finsupp.single l (1 : F) := by simp
  rw [this, map_smul]
  exact Submodule.smul_mem _ _ (h l hl)

omit [CharP F 2] in
lemma dl_sup (l : List α) : dl F l ∈ Sup F {m | m.length + 1 = l.length ∧ m.Sublist l} := by
  induction l with
  | nil => simp [dl]
  | cons a l ih =>
    refine add_mem (Finsupp.single_mem_supported F _ (by simp)) ?_
    refine sup_map (cone F a) ?_ ih
    intro m hm
    rw [cone_single]
    exact Finsupp.single_mem_supported F _ (by simpa using hm)

omit [CharP F 2] in
/-- A symmetric chain on lists that are moved by an involution is of the form `c + T c`. -/
lemma exists_half {T : α → α} (hT : Function.Involutive T) {G : Set (List α)}
    (hfree : ∀ l ∈ G, l.map T ≠ l) {x : List α →₀ F} (hx : x ∈ Sup F G)
    (hs : mp F T x = x) : ∃ c ∈ Sup F G, x = c + mp F T c := by
  classical
  have hTT : Function.Involutive (List.map T) := fun l => by
    rw [List.map_map, hT.comp_self, List.map_id]
  let r : List α → Prop := fun l => WellOrderingRel l (l.map T)
  have hval : ∀ l, x (l.map T) = x l := by
    intro l
    have h := DFunLike.congr_fun hs (l.map T)
    rw [mp, Finsupp.lmapDomain_apply, Finsupp.mapDomain_apply_of_injective hTT.injective] at h
    exact h.symm
  refine ⟨x.filter r, ?_, ?_⟩
  · intro l hl
    refine hx (Finsupp.mem_support_iff.2 fun h => Finsupp.mem_support_iff.1 hl ?_)
    rw [Finsupp.filter_apply, h, ite_self]
  · ext l
    have h2 : mp F T (x.filter r) l = x.filter r (l.map T) := by
      conv_lhs => rw [← hTT l]
      rw [mp, Finsupp.lmapDomain_apply, Finsupp.mapDomain_apply_of_injective hTT.injective]
    rw [add_apply, h2, Finsupp.filter_apply, Finsupp.filter_apply, hval]
    by_cases hl : x l = 0
    · simp [hl]
    · have hne := hfree l (hx (Finsupp.mem_support_iff.2 hl))
      rcases trichotomous_of WellOrderingRel l (l.map T) with h | h | h
      · have h' : ¬ r (l.map T) := by
          simp only [r, hTT l]; exact asymm_of WellOrderingRel h
        rw [ite_eq_left (show r l from h), ite_eq_right h', add_zero]
      · exact absurd h.symm hne
      · have h' : r (l.map T) := by simp only [r, hTT l]; exact h
        rw [ite_eq_right (show ¬ r l from asymm_of WellOrderingRel h), ite_eq_left h', zero_add]

/-- Two families of cochains with the same formal coboundary agree on symmetric cycles. -/
lemma indep {T : α → α} (hT : Function.Involutive T) (G : Set (List α))
    (hsub : ∀ l ∈ G, ∀ m, m.Sublist l → m ∈ G)
    (hfree : ∀ l ∈ G, l ≠ [] → l.map T ≠ l) (n : ℕ)
    (B C : ℕ → (List α →₀ F) →ₗ[F] F)
    (hB : ∀ k < n, ∀ l ∈ G, l.length = k + 1 →
      B (k + 1) (Finsupp.single l 1) + B (k + 1) (Finsupp.single (l.map T) 1) = B k (dl F l))
    (hC : ∀ k < n, ∀ l ∈ G, l.length = k + 1 →
      C (k + 1) (Finsupp.single l 1) + C (k + 1) (Finsupp.single (l.map T) 1) = C k (dl F l))
    (h0 : B 0 (Finsupp.single [] 1) = C 0 (Finsupp.single [] 1)) :
    ∀ k ≤ n, ∀ x ∈ Sup F {l | l ∈ G ∧ l.length = k}, mp F T x = x → d F x = 0 → B k x = C k x := by
  have key : ∀ (B : ℕ → (List α →₀ F) →ₗ[F] F) (k : ℕ), (∀ l ∈ G, l.length = k + 1 →
      B (k + 1) (Finsupp.single l 1) + B (k + 1) (Finsupp.single (l.map T) 1) = B k (dl F l)) →
      ∀ c ∈ Sup F {l | l ∈ G ∧ l.length = k + 1}, B (k + 1) (c + mp F T c) = B k (d F c) := by
    intro B k h c hc
    refine sup_induction (p := fun c => B (k + 1) (c + mp F T c) = B k (d F c)) hc (by simp)
      (fun x y hx hy => ?_) ?_
    · simp only [map_add] at hx hy ⊢; rw [← hx, ← hy]; abel
    · intro l hl c
      have e : ∀ m : List α, Finsupp.single m c = c • Finsupp.single m (1 : F) := by simp
      rw [mp_single, e l, e (l.map T), ← smul_add, map_smul, map_smul, map_add, h l hl.1 hl.2,
        d_single, one_smul, map_smul]
  intro k
  induction k with
  | zero =>
    intro _ x hx _ _
    refine sup_induction (p := fun x => B 0 x = C 0 x) hx (by simp)
      (fun x y hx hy => by simp only [map_add, hx, hy]) ?_
    intro l hl c
    have : l = [] := List.length_eq_zero_iff.1 hl.2
    have e : Finsupp.single l c = c • Finsupp.single [] (1 : F) := by simp [this]
    rw [e, map_smul, map_smul, h0]
  | succ k ih =>
    intro hk x hx hs hd
    obtain ⟨c, hc, rfl⟩ := exists_half hT (G := {l | l ∈ G ∧ l.length = k + 1})
      (fun l hl => hfree l hl.1 (by rintro rfl; simp at hl)) hx hs
    rw [key B k (hB k (by omega)) c hc, key C k (hC k (by omega)) c hc]
    refine ih (by omega) _ ?_ ?_ (d_d c)
    · refine sup_map (d F) ?_ hc
      intro l hl
      rw [d_single, one_smul]
      refine Finsupp.supported_mono ?_ (dl_sup l)
      intro m hm
      exact ⟨hsub l hl.1 m hm.2, by have := hm.1; have := hl.2; omega⟩
    · rw [map_add, ← mp_d] at hd
      have := eq_neg_of_add_eq_zero_right hd
      rw [this, neg_eq_iff_add_eq_zero]
      exact add_self_mod (F := F) _

end EmbShift
