module

public import EmbShift.VK

@[expose] public section

/-! Pairs of disjoint faces, and the vanishing theorem for embedded complexes. -/

namespace EmbShift

variable {F : Type*} [CommRing F] [CharP F 2]
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- `A S T` is `1` if the elements of `S` and `T` alternate, starting with `S`. -/
def A (F : Type*) [CommRing F] (S T : Finset V) : F := altF F true (fun v => decide (v ∈ S)) (S ∪ T)

omit [Fintype V] in
/-- The coboundary formula for `A`. -/
lemma A_cob {S T : Finset V} (h : Disjoint S T) :
    ∑ x ∈ S, A F (S.erase x) T + ∑ x ∈ T, A F S (T.erase x) = A F S T + A F T S := by
  have h1 := altF_coboundary (F := F) true (fun v => decide (v ∈ S)) (S ∪ T)
  rw [Finset.sum_union h] at h1
  have e1 : A F T S = altF F (!true) (fun v => decide (v ∈ S)) (S ∪ T) := by
    rw [← altF_not, A, Finset.union_comm]
    refine altF_congr fun x hx => ?_
    rcases Finset.mem_union.1 hx with hx | hx
    · simp [hx, Finset.disjoint_left.1 h hx]
    · simp [hx, Finset.disjoint_right.1 h hx]
  rw [e1, A, ← h1]
  congr 1
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hxT := Finset.disjoint_left.1 h hx
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hxT, A]
    refine altF_congr fun y hy => ?_
    have : y ≠ x := by
      rintro rfl
      rcases Finset.mem_union.1 hy with hy | hy
      · exact Finset.notMem_erase _ _ hy
      · exact hxT hy
    simp [this]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (Finset.disjoint_right.1 h hx), A]

omit [CharP F 2] in
lemma alt_count (l : List Bool) : ∀ b, alt F b l ≠ 0 →
    l.count (!b) ≤ l.count b ∧ l.count b ≤ l.count (!b) + 1 := by
  induction l with
  | nil => intro b _; simp
  | cons a l ih =>
    intro b h
    simp only [alt] at h
    split_ifs at h with hab
    · have := ih _ h
      subst hab
      cases a <;> simp at this ⊢ <;> omega
    · exact absurd rfl h

omit [CharP F 2] [Fintype V] in
lemma A_card {S T : Finset V} (h : Disjoint S T) (hA : A F S T ≠ 0) :
    T.card ≤ S.card ∧ S.card ≤ T.card + 1 := by
  have h1 := alt_count _ _ hA
  have hc : ∀ b : Bool, (((S ∪ T).sort (· ≤ ·)).map (fun v => decide (v ∈ S))).count b =
      ((S ∪ T).filter (fun v => decide (v ∈ S) = b)).card := by
    intro b
    rw [List.count, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((Finset.sort_nodup _ _).filter _)]
    congr 1
    ext v
    simp
  rw [hc, hc] at h1
  have e1 : (S ∪ T).filter (fun v => decide (v ∈ S) = true) = S := by
    ext v; simp only [Finset.mem_filter, Finset.mem_union, decide_eq_true_eq]; tauto
  have e2 : (S ∪ T).filter (fun v => decide (v ∈ S) = !true) = T := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_union, Bool.not_true, decide_eq_false_iff_not]
    have : v ∈ S → v ∉ T := fun hv => Finset.disjoint_left.1 h hv
    tauto
  rwa [e1, e2] at h1

omit [CharP F 2] [Fintype V] in
lemma altF_split (C : Finset V) : ∀ b,
    ∑ S ∈ C.powerset, altF F b (fun v => decide (v ∈ S)) C = 1 := by
  induction C using Finset.induction_on_min with
  | empty => intro b; simp [altF, alt]
  | insert m C h ih =>
    intro b
    have hm : m ∉ C := fun hm => lt_irrefl _ (h m hm)
    rw [Finset.sum_powerset_insert hm]
    have e : ∀ σ : V → Bool, altF F b σ (insert m C) = if σ m = b then altF F (!b) σ C else 0 := by
      intro σ; rw [altF, sort_insert_min h]; rfl
    have e1 : ∀ S ∈ C.powerset, altF F b (fun v => decide (v ∈ S)) (insert m C) =
        if false = b then altF F (!b) (fun v => decide (v ∈ S)) C else 0 := by
      intro S hS
      have : m ∉ S := fun hmS => hm (Finset.mem_powerset.1 hS hmS)
      rw [e]; simp [this]
    have e2 : ∀ S ∈ C.powerset, altF F b (fun v => decide (v ∈ insert m S)) (insert m C) =
        if true = b then altF F (!b) (fun v => decide (v ∈ S)) C else 0 := by
      intro S hS
      rw [e]
      have : altF F (!b) (fun v => decide (v ∈ insert m S)) C =
          altF F (!b) (fun v => decide (v ∈ S)) C := by
        refine altF_congr fun x hx => ?_
        have : x ≠ m := fun h => hm (h ▸ hx)
        simp [this]
      rw [this]; simp
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
    cases b <;> simp [ih]

omit [CharP F 2] [Fintype V] in
lemma A_split (C : Finset V) : ∑ S ∈ C.powerset, A F S (C \ S) = 1 := by
  rw [← altF_split (F := F) C true]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [A, Finset.union_sdiff_of_subset (Finset.mem_powerset.1 hS)]

/-- Reindexing pairs `(S, x ∈ S)` as pairs `(R, x ∉ R)`. -/
lemma sum_erase {M : Type*} [AddCommMonoid M] (f : Finset V → Finset V → M) :
    ∑ S, ∑ x ∈ S, f S (S.erase x) = ∑ R, ∑ x ∈ Rᶜ, f (insert x R) R := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.1.erase p.2, p.2⟩) (fun p _ => ⟨insert p.2 p.1, p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, x⟩ h; simp
  · rintro ⟨S, x⟩ h; simp
  · rintro ⟨S, x⟩ h
    have : x ∈ S := by simpa using h
    simp [Finset.insert_erase this]
  · rintro ⟨S, x⟩ h
    have : x ∉ S := by simpa using h
    simp [Finset.erase_insert this]
  · rintro ⟨S, x⟩ h
    have : x ∈ S := by simpa using h
    simp [Finset.insert_erase this]

omit [CharP F 2] in
/-- The boundary and coboundary of pairs are adjoint. -/
lemma pair_adj {M : Type*} [AddCommGroup M] [Module F M] (z : Finset V → Finset V → F)
    (L : Finset V → Finset V → M) :
    ∑ S, ∑ T, z S T • (∑ x ∈ S, L (S.erase x) T + ∑ x ∈ T, L S (T.erase x)) =
      ∑ R, ∑ T, (∑ x ∈ Rᶜ, z (insert x R) T + ∑ x ∈ Tᶜ, z R (insert x T)) • L R T := by
  simp only [smul_add, add_smul, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul]
  congr 1
  · rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun R T => ∑ x ∈ Rᶜ, z (insert x R) T • L R T)]
    exact Finset.sum_congr rfl fun T _ => sum_erase (fun S R => z S T • L R T)
  · exact Finset.sum_congr rfl fun S _ => sum_erase (fun T R => z S T • L S R)

/-- The points with nonnegative coordinates supported on `S`. -/
def Cell (S : Finset V) : Set (V → ℝ) := {x | 0 ≤ x ∧ ∀ v ∉ S, x v = 0}

/-- A map from the cone over `K` to `ℝ ^ D` that separates disjoint faces. -/
def Emb (K : Finset V → Prop) (D : ℕ) : Prop :=
  ∃ φ : (V → ℝ) → (Fin D → ℝ), ContinuousOn φ (⋃ S ∈ {S | K S}, Cell S) ∧
    ∀ S T, K S → K T → Disjoint S T → ∀ x ∈ Cell S, ∀ y ∈ Cell T, φ x = φ y → x = 0 ∧ y = 0

/-- The vertices of the deleted join. -/
def pt (v : V) (b : Bool) : (V → ℝ) × (V → ℝ) :=
  if b then (Pi.single v 1, 0) else (0, Pi.single v 1)

/-- The exchange of the two factors. -/
def swp : ((V → ℝ) × (V → ℝ)) →ₗ[ℝ] ((V → ℝ) × (V → ℝ)) :=
  LinearMap.prod (LinearMap.snd ℝ _ _) (LinearMap.fst ℝ _ _)

omit [Fintype V] in
lemma swp_pt (v : V) (b : Bool) : swp (pt v b) = pt v (!b) := by cases b <;> rfl

/-- The list of vertices of a cell of the deleted join. -/
noncomputable def lst (S T : Finset V) : List ((V → ℝ) × (V → ℝ)) :=
  ((S ∪ T).sort (· ≤ ·)).map (fun v => pt v (decide (v ∈ S)))

omit [Fintype V] in
lemma lst_swp {S T : Finset V} (h : Disjoint S T) : (lst S T).map swp = lst T S := by
  rw [lst, lst, List.map_map, Finset.union_comm]
  refine List.map_congr_left fun v hv => ?_
  have hv := (Finset.mem_sort _).1 hv
  simp only [Function.comp, swp_pt]
  rcases Finset.mem_union.1 hv with hv | hv
  · simp [hv, Finset.disjoint_right.1 h hv]
  · simp [hv, Finset.disjoint_left.1 h hv]

omit [CharP F 2] [Fintype V] in
lemma dl_lst {S T : Finset V} (h : Disjoint S T) : dl F (lst S T) =
    ∑ x ∈ S, Finsupp.single (lst (S.erase x) T) 1 +
      ∑ x ∈ T, Finsupp.single (lst S (T.erase x)) 1 := by
  rw [lst, dl_sort, Finset.sum_union h]
  congr 1
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hxT := Finset.disjoint_left.1 h hx
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hxT, lst]
    congr 1
    refine List.map_congr_left fun y hy => ?_
    have hy := (Finset.mem_sort _).1 hy
    have : y ≠ x := by
      rintro rfl
      rcases Finset.mem_union.1 hy with hy | hy
      · exact Finset.notMem_erase _ _ hy
      · exact hxT hy
    simp [this]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (Finset.disjoint_right.1 h hx), lst]

/-- The cells of the deleted join. -/
def jcell (S T : Finset V) : Set ((V → ℝ) × (V → ℝ)) :=
  {p | p.1 ∈ Cell S ∧ p.2 ∈ Cell T ∧ ∑ v, p.1 v + ∑ v, p.2 v = 1}

omit [LinearOrder V] in
lemma jcell_convex (S T : Finset V) : Convex ℝ (jcell S T) := by
  rintro ⟨x, y⟩ ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, h⟩ ⟨x2, y2⟩ ⟨⟨hx2, hx2'⟩, ⟨hy2, hy2'⟩, h2⟩ a b ha hb hab
  simp only at hx hx' hy hy' h hx2 hx2' hy2 hy2' h2
  refine ⟨⟨?_, fun v hv => ?_⟩, ⟨?_, fun v hv => ?_⟩, ?_⟩
  · exact add_nonneg (smul_nonneg ha hx) (smul_nonneg hb hx2)
  · simp [hx' v hv, hx2' v hv]
  · exact add_nonneg (smul_nonneg ha hy) (smul_nonneg hb hy2)
  · simp [hy' v hv, hy2' v hv]
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    linear_combination a * h + b * h2 + hab

omit [LinearOrder V] in
lemma jcell_compact (S T : Finset V) : IsCompact (jcell S T) := by
  have hcl : IsClosed (jcell S T) := by
    have e : jcell S T = {p | 0 ≤ p.1} ∩ (⋂ v ∈ {v | v ∉ S}, {p | p.1 v = 0}) ∩
        ({p | 0 ≤ p.2} ∩ ⋂ v ∈ {v | v ∉ T}, {p | p.2 v = 0}) ∩
        {p | ∑ v, p.1 v + ∑ v, p.2 v = 1} := by
      ext p; simp [jcell, Cell, and_assoc]
    rw [e]
    refine ((((isClosed_le continuous_const continuous_fst).inter ?_)).inter
      ((isClosed_le continuous_const continuous_snd).inter ?_)).inter
      (isClosed_eq (by fun_prop) continuous_const)
    · exact isClosed_biInter fun v _ => isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_biInter fun v _ => isClosed_eq (by fun_prop) continuous_const
  refine (isCompact_Icc (a := (0 : (V → ℝ) × (V → ℝ))) (b := (1, 1))).of_isClosed_subset hcl ?_
  rintro ⟨x, y⟩ ⟨⟨hx, -⟩, ⟨hy, -⟩, h⟩
  simp only at hx hy h
  refine ⟨⟨hx, hy⟩, fun v => ?_, fun v => ?_⟩
  · have : x v ≤ ∑ i, x i := Finset.single_le_sum (fun i _ => hx i) (Finset.mem_univ v)
    have h3 : 0 ≤ ∑ i, y i := Finset.sum_nonneg (fun i _ => hy i)
    simp only [Pi.one_apply]; linarith
  · have : y v ≤ ∑ i, y i := Finset.single_le_sum (fun i _ => hy i) (Finset.mem_univ v)
    have h3 : 0 ≤ ∑ i, x i := Finset.sum_nonneg (fun i _ => hx i)
    simp only [Pi.one_apply]; linarith

/-- The vanishing theorem: a symmetric cycle of pairs of disjoint faces of a complex that embeds in
the sphere of dimension `D - 1` has alternation number zero. -/
theorem vk {D : ℕ} [NeZero D] {K : Finset V → Prop} (hK : Emb K D)
    (z : Finset V → Finset V → F) (hsym : ∀ S T, z S T = z T S)
    (hz : ∀ S T, z S T ≠ 0 → K S ∧ K T ∧ Disjoint S T ∧ S.card + T.card = D + 1)
    (hb : ∀ R T, ∑ x ∈ Rᶜ, z (insert x R) T + ∑ x ∈ Tᶜ, z R (insert x T) = 0) :
    ∑ S, ∑ T, z S T * A F S T = 0 := by
  classical
  obtain ⟨φ, hφ, hinj⟩ := hK
  let 𝒞 : Set (Set ((V → ℝ) × (V → ℝ))) :=
    (fun p : Finset V × Finset V => jcell p.1 p.2) '' {p | K p.1 ∧ K p.2 ∧ Disjoint p.1 p.2}
  let g : (V → ℝ) × (V → ℝ) → Fin D → ℝ := fun p => φ p.1 - φ p.2
  let x : List ((V → ℝ) × (V → ℝ)) →₀ F := ∑ S, ∑ T, z S T • Finsupp.single (lst S T) 1
  have hsplit : ∀ (P : Finset V → Finset V → F → List ((V → ℝ) × (V → ℝ)) →₀ F)
      (Q : Finset V → Finset V → F → List ((V → ℝ) × (V → ℝ)) →₀ F),
      (∀ S T, P S T 0 = Q S T 0) → (∀ S T, Disjoint S T → P S T (z S T) = Q S T (z S T)) →
      ∑ S, ∑ T, P S T (z S T) = ∑ S, ∑ T, Q S T (z S T) := by
    intro P Q h0 h
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
    by_cases hST : z S T = 0
    · rw [hST, h0]
    · exact h S T (hz S T hST).2.2.1
  have key := vk_abs (F := F) (D := D) swp (fun p => rfl) 𝒞 ?_ ?_ g ?_ ?_ ?_
    {p | ∃ v b, p = pt v b} (fun p => decide (0 < ∑ v, p.1 v)) ?_ x ?_ ?_ ?_
  · simp only [x, map_sum, map_smul, ev_single, one_mul, smul_eq_mul] at key
    rw [← key]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
    congr 1
    rw [A, altF, lst, List.map_map]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    by_cases hv : v ∈ S <;> simp [pt, hv]
  · rintro _ ⟨p, -, rfl⟩; exact jcell_convex _ _
  · refine Set.Finite.isCompact_sUnion ((Set.toFinite _).image _) ?_
    rintro _ ⟨p, -, rfl⟩; exact jcell_compact _ _
  · refine ContinuousOn.sub (hφ.comp continuousOn_fst ?_) (hφ.comp continuousOn_snd ?_)
    · rintro p ⟨_, ⟨q, hq, rfl⟩, hp⟩
      exact Set.mem_biUnion (show q.1 ∈ {S | K S} from hq.1) hp.1
    · rintro p ⟨_, ⟨q, hq, rfl⟩, hp⟩
      exact Set.mem_biUnion (show q.2 ∈ {S | K S} from hq.2.1) hp.2.1
  · intro p _; simp [g, swp]
  · rintro p ⟨_, ⟨q, hq, rfl⟩, hp⟩ h0
    have := hinj q.1 q.2 hq.1 hq.2.1 hq.2.2 p.1 hp.1 p.2 hp.2.1 (sub_eq_zero.1 h0)
    have h1 := hp.2.2
    rw [this.1, this.2] at h1
    simp at h1
  · rintro p ⟨v, b, rfl⟩
    rw [swp_pt]; cases b <;> simp [pt]
  · refine Submodule.sum_mem _ fun S _ => Submodule.sum_mem _ fun T _ => ?_
    by_cases hST : z S T = 0
    · rw [hST, zero_smul]; exact zero_mem _
    · obtain ⟨h1, h2, h3, h4⟩ := hz S T hST
      refine Submodule.smul_mem _ _ (Finsupp.single_mem_supported F _ ⟨⟨?_, ?_⟩, ?_⟩)
      · intro p hp
        obtain ⟨v, -, rfl⟩ := List.mem_map.1 hp
        exact ⟨_, _, rfl⟩
      · refine ⟨_, ⟨(S, T), ⟨h1, h2, h3⟩, rfl⟩, fun p hp => ?_⟩
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
        have hv := (Finset.mem_sort _).1 hv
        have hsing : ∀ R : Finset V, v ∈ R → (Pi.single v 1 : V → ℝ) ∈ Cell R := fun R hR =>
          ⟨Pi.single_nonneg.2 zero_le_one, fun w hw => Pi.single_eq_of_ne (by rintro rfl; exact hw hR) _⟩
        have h0 : ∀ R : Finset V, (0 : V → ℝ) ∈ Cell R := fun R => ⟨le_rfl, fun _ _ => rfl⟩
        by_cases hvS : v ∈ S
        · simpa [pt, hvS, jcell] using ⟨hsing S hvS, h0 T⟩
        · have hvT : v ∈ T := (Finset.mem_union.1 hv).resolve_left hvS
          simpa [pt, hvS, jcell] using ⟨h0 S, hsing T hvT⟩
      · rw [lst, List.length_map, Finset.length_sort, Finset.card_union_of_disjoint h3, h4]
  · simp only [x, map_sum, map_smul, mp_single]
    rw [hsplit (fun S T c => c • Finsupp.single ((lst S T).map swp) 1)
      (fun S T c => c • Finsupp.single (lst T S) 1) (by simp)
      (fun S T h => by simp only [lst_swp h]), Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
    rw [hsym]
  · simp only [x, map_sum, map_smul, d_single, one_smul]
    rw [hsplit (fun S T c => c • dl F (lst S T))
      (fun S T c => c • (∑ x ∈ S, Finsupp.single (lst (S.erase x) T) 1 +
        ∑ x ∈ T, Finsupp.single (lst S (T.erase x)) 1)) (by simp)
      (fun S T h => by simp only [dl_lst h]),
      pair_adj z (fun S T => Finsupp.single (lst S T) (1 : F))]
    simp [hb]

end EmbShift
