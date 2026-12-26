module

public import EmbShift.Defs

@[expose] public section

/-! The combinatorics of the shifted complex of a cyclic polytope. -/

namespace EmbShift

variable {N : ℕ}

lemma exists_of_notMem_cyc {D : ℕ} {H : Finset (Fin N)} (hH : H.card ≤ D) (h : H ∉ cyc D N) :
    ∃ q : ℕ, ∃ b : Fin N, D < N ∧ (H.filter fun v : Fin N => q < (v : ℕ)).card = D - q ∧ q < b ∧
      (b : ℕ) ≤ D - q ∧ b ∉ H := by
  classical
  by_cases hN : N ≤ D
  · refine absurd ⟨Finset.univ, Finset.subset_univ _, ?_, fun a ha => absurd (Finset.mem_univ a) ha⟩ h
    rw [Finset.card_univ, Fintype.card_fin, min_eq_right hN]
  push Not at hN
  let G : ℕ → Finset (Fin N) := fun q => Finset.univ.filter fun v => (v : ℕ) < q ∨ v ∈ H
  have hG : ∀ q v, v ∈ G q ↔ (v : ℕ) < q ∨ v ∈ H := fun q v => by simp [G]
  let q := Nat.findGreatest (fun q => (G q).card ≤ D) N
  have h0 : (G 0).card ≤ D := by
    have : G 0 = H := by ext v; simp [hG]
    rwa [this]
  have hq : (G q).card ≤ D := Nat.findGreatest_spec (P := fun q => (G q).card ≤ D) (Nat.zero_le N) h0
  have hqN : q < N := by
    refine lt_of_le_of_ne (Nat.findGreatest_le N) fun he => ?_
    have : G q = Finset.univ := by ext v; simp [hG, he]
    rw [this, Finset.card_univ, Fintype.card_fin] at hq
    omega
  have hq1 : D < (G (q + 1)).card := by
    by_contra hlt
    have := Nat.le_findGreatest (P := fun q => (G q).card ≤ D) (show q + 1 ≤ N by omega) (not_lt.1 hlt)
    change q + 1 ≤ q at this
    omega
  have hins : G (q + 1) = insert ⟨q, hqN⟩ (G q) := by
    ext v
    simp only [hG, Finset.mem_insert, Fin.ext_iff, Nat.lt_succ_iff_lt_or_eq]
    tauto
  have hqH : (⟨q, hqN⟩ : Fin N) ∉ H := by
    intro hm
    rw [hins, Finset.insert_eq_of_mem ((hG _ _).2 (Or.inr hm))] at hq1
    omega
  have hcard : (G q).card = D := by
    have := Finset.card_insert_le (⟨q, hqN⟩ : Fin N) (G q)
    rw [← hins] at this
    omega
  have hsplit : (G q).card = q + (H.filter fun v : Fin N => q < (v : ℕ)).card := by
    have e : G q = (Finset.univ.filter fun v : Fin N => (v : ℕ) < q) ∪
        H.filter fun v : Fin N => q < (v : ℕ) := by
      ext v
      simp only [hG, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · rcases lt_trichotomy (v : ℕ) q with h1 | h1 | h1
          · exact Or.inl h1
          · exact absurd (by rwa [show v = ⟨q, hqN⟩ from Fin.ext h1] at h) hqH
          · exact Or.inr ⟨h, h1⟩
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr h.1
    rw [e, Finset.card_union_of_disjoint]
    · congr 1
      have := Fin.card_filter_val_lt (n := N) (m := q)
      rw [this, min_eq_right hqN.le]
    · refine Finset.disjoint_left.2 fun v h1 h2 => ?_
      have h1 := (Finset.mem_filter.1 h1).2
      have h2 := (Finset.mem_filter.1 h2).2
      omega
  have h2 : ¬ ∀ a ∉ G q, ∀ b : Fin N, a < b → (a : ℕ) + b ≤ D → b ∈ G q := fun h3 =>
    h ⟨G q, fun v hv => (hG _ _).2 (Or.inr hv), by rw [hcard, min_eq_left hN.le], h3⟩
  push Not at h2
  obtain ⟨a, ha, b, hab, habD, hb⟩ := h2
  rw [hG] at ha hb
  push Not at ha hb
  have : (a : ℕ) < b := hab
  exact ⟨q, b, hN, by omega, by omega, by omega, hb.2⟩

lemma LexLt.union {A R S : Finset (Fin N)} (h : LexLt R S)
    (hR : Disjoint A R) : LexLt (A ∪ R) (A ∪ S) := by
  obtain ⟨v, h1, h2, h3⟩ := h
  refine ⟨v, Finset.mem_union_right _ h1, ?_, fun u hu => ?_⟩
  · rw [Finset.mem_union, not_or]
    exact ⟨Finset.disjoint_right.1 hR h1, h2⟩
  · rw [Finset.mem_union, Finset.mem_union, h3 u hu]

/-- The sets that come before a set `G ⊆ (q, N)` omitting some `b ≤ s`. -/
lemma lexLt_of {q s : ℕ} {G R : Finset (Fin N)} {b : Fin N} (hG : ∀ v ∈ G, q < (v : ℕ))
    (hb : b ∉ G) (hqb : q < (b : ℕ)) (hbs : (b : ℕ) ≤ s)
    (hR : (∃ v ∈ R, (v : ℕ) ≤ q) ∨ ∀ v : Fin N, q < (v : ℕ) → (v : ℕ) ≤ s → v ∈ R) : LexLt R G := by
  classical
  have hne : (Finset.univ.filter fun v => v ∈ R ∧ v ∉ G ∧ (v : ℕ) ≤ s).Nonempty := by
    rcases hR with ⟨v, h1, h2⟩ | h
    · exact ⟨v, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                   exact ⟨h1, fun h => by have := hG v h; omega, by omega⟩⟩
    · exact ⟨b, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                   exact ⟨h b hqb hbs, hb, hbs⟩⟩
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image _ id hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at hv hmin
  refine ⟨v, hv.1, hv.2.1, fun u hu => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · by_contra h2
    have := hmin u ⟨h1, h2, by have : (u : ℕ) < v := hu; omega⟩
    exact absurd hu (not_lt.2 this)
  · have h3 := hG u h1
    have h4 : (u : ℕ) < v := hu
    rcases hR with ⟨x, h5, h6⟩ | h
    · have := hmin x ⟨h5, fun h => by have := hG x h; omega, by omega⟩
      have : (v : ℕ) ≤ x := this
      omega
    · exact h u h3 (by omega)

end EmbShift
