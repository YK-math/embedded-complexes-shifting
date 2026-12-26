module

public import EmbShift.Subdiv

@[expose] public section

/-! Ky Fan's alternation cochain on labelled lists. -/

namespace EmbShift

variable {F : Type*} [CommRing F] [CharP F 2]
variable {ι β : Type*} [LinearOrder ι]

omit [CharP F 2] in
lemma sort_insert_min {m : ι} {C : Finset ι} (h : ∀ x ∈ C, m < x) :
    (insert m C).sort (· ≤ ·) = m :: C.sort (· ≤ ·) :=
  Finset.sort_insert (h₁ := fun x hx => (h x hx).le) (h₂ := fun hm => lt_irrefl _ (h m hm))

omit [CharP F 2] in
/-- The boundary of the increasing list of a finite set. -/
lemma dl_sort (f : ι → β) (C : Finset ι) :
    dl F ((C.sort (· ≤ ·)).map f) =
      ∑ x ∈ C, Finsupp.single (((C.erase x).sort (· ≤ ·)).map f) 1 := by
  induction C using Finset.induction_on_min with
  | empty => simp [dl]
  | insert m C h ih =>
    have hm : m ∉ C := fun hm => lt_irrefl _ (h m hm)
    rw [sort_insert_min h, List.map_cons, dl, ih, Finset.sum_insert hm, Finset.erase_insert hm,
      map_sum]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    have hne : m ≠ x := fun e => hm (e ▸ hx)
    rw [Finset.erase_insert_of_ne hne, sort_insert_min
      (fun y hy => h y (Finset.mem_of_mem_erase hy)), cone_single, List.map_cons]

/-- The alternation cochain on finite sets, for a choice of signs. -/
def altF (F : Type*) [CommRing F] (b : Bool) (σ : ι → Bool) (C : Finset ι) : F :=
  alt F b ((C.sort (· ≤ ·)).map σ)

lemma altF_coboundary (b : Bool) (σ : ι → Bool) (C : Finset ι) :
    ∑ x ∈ C, altF F b σ (C.erase x) = altF F b σ C + altF F (!b) σ C := by
  have h := ev_alt_dl (F := F) id ((C.sort (· ≤ ·)).map σ) b
  rw [dl_sort, map_sum] at h
  simpa [altF] using h

omit [CharP F 2] in
lemma altF_congr {b : Bool} {σ τ : ι → Bool} {C : Finset ι} (h : ∀ x ∈ C, σ x = τ x) :
    altF F b σ C = altF F b τ C := by
  unfold altF
  congr 1
  exact List.map_congr_left fun x hx => h x ((Finset.mem_sort _).1 hx)

omit [CharP F 2] in
lemma alt_not (l : List Bool) : ∀ b, alt F b (l.map (!·)) = alt F (!b) l := by
  induction l with
  | nil => intro b; rfl
  | cons a l ih => intro b; simp only [List.map_cons, alt, ih]; cases a <;> cases b <;> simp

omit [CharP F 2] in
lemma altF_not (b : Bool) (σ : ι → Bool) (C : Finset ι) :
    altF F b (fun x => !σ x) C = altF F (!b) σ C := by
  unfold altF
  rw [← alt_not, List.map_map]; rfl

/-- Exterior multiplication by a vertex. -/
noncomputable def wed (F : Type*) [CommRing F] (i : ι) : (Finset ι →₀ F) →ₗ[F] (Finset ι →₀ F) :=
  Finsupp.linearCombination F
    (fun C => if i ∈ C then 0 else Finsupp.single (insert i C) 1)

/-- The boundary on unordered chains. -/
noncomputable def dF (F : Type*) [CommRing F] : (Finset ι →₀ F) →ₗ[F] (Finset ι →₀ F) :=
  Finsupp.linearCombination F (fun C => ∑ x ∈ C, Finsupp.single (C.erase x) 1)

lemma dF_wed (i : ι) (y : Finset ι →₀ F) : dF F (wed F i y) = y + wed F i (dF F y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single C c =>
    have e : Finsupp.single C c = c • Finsupp.single C (1 : F) := by simp
    rw [e, map_smul, map_smul, map_smul, map_smul, ← smul_add]
    congr 1
    simp only [wed, dF, Finsupp.linearCombination_single, one_smul, map_sum]
    by_cases hi : i ∈ C
    · rw [ite_eq_left hi, map_zero, Finset.sum_eq_single_of_mem i hi]
      · rw [ite_eq_right (by simp), Finset.insert_erase hi]
        exact (add_self_mod (F := F) _).symm
      · intro x _ hx
        rw [ite_eq_left (Finset.mem_erase.2 ⟨hx.symm, hi⟩)]
    · rw [ite_eq_right hi, Finsupp.linearCombination_single, one_smul, Finset.sum_insert hi,
        Finset.erase_insert hi]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      have hne : i ≠ x := fun e => hi (e ▸ hx)
      rw [ite_eq_right (fun h => hi (Finset.mem_of_mem_erase h)), Finset.erase_insert_of_ne hne]

/-- The unordered chain of a list; zero if there is a repetition. -/
noncomputable def Phi (F : Type*) [CommRing F] : List ι → (Finset ι →₀ F)
  | [] => Finsupp.single ∅ 1
  | i :: l => wed F i (Phi F l)

/-- The linear extension of `Phi`. -/
noncomputable def PhiL (F : Type*) [CommRing F] : (List ι →₀ F) →ₗ[F] (Finset ι →₀ F) :=
  Finsupp.linearCombination F (Phi F)

omit [CharP F 2] in
lemma PhiL_cone (i : ι) (x : List ι →₀ F) : PhiL F (cone F i x) = wed F i (PhiL F x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single l c => simp [PhiL, Phi]

lemma dF_Phi (l : List ι) : dF F (Phi F l) = PhiL F (dl F l) := by
  induction l with
  | nil => simp [Phi, dF, dl]
  | cons i l ih => rw [Phi, dF_wed, dl, map_add, PhiL_cone, ih]; simp [PhiL]

omit [CharP F 2] in
lemma Phi_supp (l : List ι) :
    Phi F l ∈ Finsupp.supported F F {C : Finset ι | C ⊆ l.toFinset ∧ C.card = l.length} := by
  induction l with
  | nil => exact Finsupp.single_mem_supported F _ (by simp)
  | cons i l ih =>
    rw [Phi, wed, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun C hC => Submodule.smul_mem _ _ ?_
    split_ifs with hi
    · exact zero_mem _
    · refine Finsupp.single_mem_supported F _ ?_
      have h := ih hC
      refine ⟨?_, by rw [Finset.card_insert_of_notMem hi, h.2, List.length_cons]⟩
      rw [List.toFinset_cons]
      exact Finset.insert_subset_insert _ h.1

/-- The linear extension of a function on finite sets. -/
noncomputable def evS (φ : Finset ι → F) : (Finset ι →₀ F) →ₗ[F] F :=
  Finsupp.linearCombination F φ

omit [CharP F 2] in
omit [LinearOrder ι] in
lemma evS_congr {φ ψ : Finset ι → F} {G : Set (Finset ι)} (h : ∀ C ∈ G, φ C = ψ C)
    {y : Finset ι →₀ F} (hy : y ∈ Finsupp.supported F F G) : evS φ y = evS ψ y := by
  simp only [evS, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun C hC => by rw [h C (hy hC)]

lemma evS_dF (b : Bool) (σ : ι → Bool) (y : Finset ι →₀ F) :
    evS (altF F b σ) (dF F y) = evS (altF F b σ) y + evS (altF F (!b) σ) y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single C c =>
    simp only [evS, dF, Finsupp.linearCombination_single, map_smul, map_sum, one_smul,
      altF_coboundary, smul_add]

/-- The signs of a labelled list. -/
def sgn (l : List (ι × Bool)) (i : ι) : Bool := decide ((i, true) ∈ l)

/-- Ky Fan's cochain on lists of labels. -/
noncomputable def fan (F : Type*) [CommRing F] (l : List (ι × Bool)) : F :=
  evS (altF F true (sgn l)) (Phi F (l.map Prod.fst))

/-- The opposite label. -/
def neg (p : ι × Bool) : ι × Bool := (p.1, !p.2)

omit [CharP F 2] in
lemma fan_nil : fan F ([] : List (ι × Bool)) = 1 := by
  simp [fan, Phi, evS, altF, alt]

omit [CharP F 2] in
lemma fan_long [Fintype ι] {l : List (ι × Bool)} (h : Fintype.card ι < l.length) :
    fan F l = 0 := by
  have h1 := Phi_supp (F := F) (l.map Prod.fst)
  have : Phi F (l.map Prod.fst) = 0 := by
    rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro C hC
    have h2 := (h1 hC).2
    have h3 := Finset.card_le_univ C
    rw [List.length_map] at h2
    omega
  rw [fan, this, map_zero]

/-- The coboundary of Fan's cochain on lists without opposite labels. -/
lemma fan_dl {l : List (ι × Bool)} (hl : ∀ i, (i, true) ∈ l → (i, false) ∉ l) :
    ev (fan F) (dl F l) = fan F l + fan F (l.map neg) := by
  have hs : ∀ m : List (ι × Bool), m.Sublist l → ∀ i ∈ m.map Prod.fst, sgn m i = sgn l i := by
    intro m hm i hi
    obtain ⟨⟨i, s⟩, h1, rfl⟩ := List.mem_map.1 hi
    simp only [sgn, decide_eq_decide]
    refine ⟨fun h => hm.subset h, fun h => ?_⟩
    cases s
    · exact absurd (hm.subset h1) (hl _ h)
    · exact h1
  have h1 : ev (fan F) (dl F l) =
      evS (altF F true (sgn l)) (PhiL F (mp F Prod.fst (dl F l))) := by
    refine sup_induction
      (p := fun x => ev (fan F) x = evS (altF F true (sgn l)) (PhiL F (mp F Prod.fst x)))
      (dl_sup l) (by simp) (fun x y hx hy => by simp only [map_add, hx, hy]) ?_
    rintro m ⟨-, hm⟩ c
    rw [ev_single, mp_single, PhiL, Finsupp.linearCombination_single, map_smul, smul_eq_mul, fan]
    congr 1
    refine evS_congr (fun C hC => altF_congr fun x hx => hs m hm x ?_) (Phi_supp _)
    simpa using hC.1 hx
  have h2 : fan F (l.map neg) = evS (altF F false (sgn l)) (Phi F (l.map Prod.fst)) := by
    have : (l.map neg).map Prod.fst = l.map Prod.fst := by rw [List.map_map]; rfl
    rw [fan, this]
    refine evS_congr (fun C hC => ?_) (Phi_supp _)
    rw [show altF F false (sgn l) C = altF F true (fun x => !sgn l x) C from
      (altF_not true (sgn l) C).symm]
    refine altF_congr fun x hx => ?_
    have hx' := hC.1 hx
    simp only [List.mem_toFinset, List.mem_map] at hx'
    obtain ⟨⟨i, s⟩, h1, rfl⟩ := hx'
    have e : ((i, true) ∈ l.map neg) ↔ (i, false) ∈ l := by
      simp [neg, List.mem_map]
    simp only [sgn, e]
    cases s
    · have : (i, true) ∉ l := fun h => hl i h h1
      simp [h1, this]
    · have := hl i h1
      simp [h1, this]
  rw [h1, mp_dl, ← dF_Phi, evS_dF, h2, fan]; rfl

end EmbShift
