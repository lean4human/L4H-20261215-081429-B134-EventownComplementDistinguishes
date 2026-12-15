import Target
import Mathlib

private theorem even_inter_symm_difference {α : Type*} [DecidableEq α]
    (A B C : Finset α) (ha : Even (C ∩ A).card) (hb : Even (C ∩ B).card) :
    Even (C ∩ ((A \ B) ∪ (B \ A))).card := by
  have he : C ∩ ((A \ B) ∪ (B \ A)) =
      ((C ∩ A) \ (C ∩ B)) ∪ ((C ∩ B) \ (C ∩ A)) := by
    ext x
    simp only [Finset.mem_inter,Finset.mem_union,Finset.mem_sdiff]
    tauto
  have hd : Disjoint ((C ∩ A) \ (C ∩ B)) ((C ∩ B) \ (C ∩ A)) := by
    apply Finset.disjoint_left.mpr
    intro x h₁ h₂
    exact (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1
  rw [he,Finset.card_union_of_disjoint hd]
  have h₁ := Finset.card_sdiff_add_card_inter (C ∩ A) (C ∩ B)
  have h₂ := Finset.card_sdiff_add_card_inter (C ∩ B) (C ∩ A)
  rw [Finset.inter_comm (C ∩ B) (C ∩ A)] at h₂
  simp only [even_iff_two_dvd] at *
  omega

theorem wishpool_solution : wishpool_target_prop := by
  intro n F S hEven hSeparates hMinimal A hA B hB hComp
  classical
  by_contra hAB
  let D := (A \ B) ∪ (B \ A)
  have hD (y : Fin n) : y ∈ D ↔ (y ∈ A ∧ y ∉ B) ∨ (y ∈ B ∧ y ∉ A) := by
    simp [D, Finset.mem_sdiff]
  have hDS : D ⊆ S := by
    intro y hy
    by_contra hys
    have hyc : y ∈ Sᶜ := Finset.mem_compl.mpr hys
    have he : y ∈ A ↔ y ∈ B := by
      have h := Finset.ext_iff.mp hComp y
      simpa only [Finset.mem_inter,hyc,and_true] using h
    exact ((hD y).mp hy).elim (fun h => h.2 (he.mp h.1)) (fun h => h.2 (he.mpr h.1))
  have hne : D.Nonempty := by
    by_contra ht
    apply hAB
    ext y
    have hn : y ∉ D := fun hy => ht ⟨y,hy⟩
    rw [hD] at hn
    tauto
  obtain ⟨x,hx⟩ := hne
  have hxs : x ∈ S := hDS hx
  have hEvenD (C : Finset (Fin n)) (hC : C ∈ F) : Even (C ∩ D).card :=
    even_inter_symm_difference A B C (hEven C hC A hA) (hEven C hC B hB)
  apply hMinimal x hxs
  intro C hC E hE hSmall
  have hAgreeExcept (y : Fin n) (hy : y ∈ S) (hyx : y ≠ x) : y ∈ C ↔ y ∈ E := by
    have hm : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hyx,hy⟩
    have hf := Finset.ext_iff.mp hSmall y
    simpa only [Finset.mem_inter,hm,and_true] using hf
  have hErase : (C ∩ D).erase x = (E ∩ D).erase x := by
    ext y
    simp only [Finset.mem_erase,Finset.mem_inter]
    constructor
    · rintro ⟨hyx,hyC,hyD⟩
      exact ⟨hyx,(hAgreeExcept y (hDS hyD) hyx).mp hyC,hyD⟩
    · rintro ⟨hyx,hyE,hyD⟩
      exact ⟨hyx,(hAgreeExcept y (hDS hyD) hyx).mpr hyE,hyD⟩
  have hAgreeX : x ∈ C ↔ x ∈ E := by
    have hc := hEvenD C hC
    have he := hEvenD E hE
    have hcard := congrArg Finset.card hErase
    simp only [even_iff_two_dvd] at hc he
    constructor
    · intro hm
      by_contra hn
      rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hm,hx⟩),
        Finset.erase_eq_of_notMem (fun him => hn (Finset.mem_inter.mp him).1)] at hcard
      have hpos := Finset.card_pos.mpr (show (C ∩ D).Nonempty from ⟨x,Finset.mem_inter.mpr ⟨hm,hx⟩⟩)
      omega
    · intro hm
      by_contra hn
      rw [Finset.erase_eq_of_notMem (fun him => hn (Finset.mem_inter.mp him).1),
        Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hm,hx⟩)] at hcard
      have hpos := Finset.card_pos.mpr (show (E ∩ D).Nonempty from ⟨x,Finset.mem_inter.mpr ⟨hm,hx⟩⟩)
      omega
  apply hSeparates C hC E hE
  ext y
  simp only [Finset.mem_inter]
  by_cases hy : y ∈ S
  · have hh : y ∈ C ↔ y ∈ E := by
      by_cases h : y = x
      · simpa [h] using hAgreeX
      · exact hAgreeExcept y hy h
    simp only [hy,and_true,hh]
  · simp only [hy,and_false]
