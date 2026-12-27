import CriticalLattice.Columns

/-! Exact accounting of signed column classes. -/
noncomputable section
namespace CriticalLattice

open Finset
open scoped Classical
variable {d r : ℕ}

namespace Packing

def group (C : Fin d → Euclid r) (i : Fin r) :=
  univ.filter fun j => C j = e i ∨ C j = -e i

def unused (C : Fin d → Euclid r) := (univ.biUnion (group C))ᶜ

def ClassData (C : Fin d → Euclid r) : Prop :=
  (∀ i, ∃ j, C j = e i) ∧ Repeated C ∧ (∃ j, C j = 0)

variable {C : Fin d → Euclid r}

@[simp] theorem mem_group {j i} : j ∈ group C i ↔ C j = e i ∨ C j = -e i := by
  simp [group]

theorem disjoint (C : Fin d → Euclid r) (i j : Fin r) (hne : i ≠ j) :
    Disjoint (group C i) (group C j) := by
  rw [disjoint_left]
  intro a hi hj
  rcases mem_group.mp hi with h₁|h₁ <;> rcases mem_group.mp hj with h₂|h₂
  · exact hne (e_inj (h₁.symm.trans h₂))
  · exact e_ne_neg i j (h₁.symm.trans h₂)
  · exact e_ne_neg j i (h₂.symm.trans h₁)
  · exact hne (e_inj (neg_injective (h₁.symm.trans h₂)))

theorem zero_unused {j} (hj : C j = 0) : j ∈ unused C := by
  simp [unused,hj,Ne.symm (e_ne_zero _),e_ne_zero]

theorem atLeastTwo (h : ClassData C) (i : Fin r) : 2 ≤ (group C i).card := by
  obtain ⟨a,ha⟩ := h.1 i
  obtain ⟨b,hne,hb⟩ := h.2.1 a (by rw [ha]; exact e_ne_zero i)
  rw [ha] at hb
  have hsub : ({b,a} : Finset (Fin d)) ⊆ group C i := by
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact mem_group.mpr hb
    · obtain rfl := mem_singleton.mp hj
      exact mem_group.mpr (.inl ha)
  simpa [hne] using card_le_card hsub

def surplus (C : Fin d → Euclid r) (i : Fin r) := (group C i).card - 2

theorem accounting (h : ClassData C) :
    (unused C).card + (∑ i, surplus C i) + 2*r = d := by
  let s := univ.biUnion (group C)
  have he : s.card = ∑ i, (group C i).card := by
    apply card_biUnion
    exact fun i _ j _ => disjoint C i j
  have he' : (∑ i, (group C i).card) = (∑ i, surplus C i) + 2*r := by
    have h₁ : ∀ i, (group C i).card = surplus C i + 2 :=
      fun i => (Nat.sub_add_cancel (atLeastTwo h i)).symm
    simp [h₁, sum_add_distrib, Nat.mul_comm]
  have h₂ : (unused C).card + s.card = d := by
    change sᶜ.card + s.card = d
    rw [card_compl, Nat.sub_add_cancel (card_le_univ _), Fintype.card_fin]
  omega

theorem atLeastOne (h : ClassData C) : 1 ≤ (unused C).card := by
  obtain ⟨j,hj⟩ := h.2.2
  exact card_pos.mpr ⟨j,zero_unused hj⟩

theorem rank_bound (h : ClassData C) : r ≤ d - K d := by
  have h₀ := accounting h
  have h₁ := atLeastOne h
  unfold K
  omega

theorem every_nonzero_used (h : ClassData C) (hr : d - K d ≤ r) {j : Fin d}
    (hj : C j ≠ 0) : ∃ i, j ∈ group C i := by
  by_contra! hh
  have h₀ := accounting h
  obtain ⟨a,ha⟩ := h.2.2
  obtain ⟨b,hne,hb⟩ := h.2.1 j hj
  have hj' : j ∈ unused C := by simpa [unused] using hh
  have hb' : b ∈ unused C := by
    rw [unused,mem_compl]
    intro h'
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h'
    apply hh i
    rw [mem_group] at hi ⊢
    rcases hb with he|he
    · rwa [← he]
    · rw [he] at hi
      exact hi.elim (fun he => Or.inr (neg_eq_iff_eq_neg.mp he))
        (fun he => Or.inl (neg_injective he))
  have hba : b ≠ a := by
    intro he
    rw [he,ha] at hb
    simp [eq_comm (a:= (0:Euclid r)),hj] at hb
  have hja : j ≠ a := by rintro rfl;exact hj ha
  have hsub : ({b,j,a} : Finset (Fin d)) ⊆ unused C := by
    simp [insert_subset,hb',hj',zero_unused ha]
  have ht : 3 ≤ (unused C).card := by simpa [hne,hba,hja] using card_le_card hsub
  unfold K at hr
  omega

theorem shape (h : ClassData C) (hr : d - K d ≤ r) (i : Fin r) :
    (group C i).card = 2 ∨ (Even d ∧ (group C i).card = 3) := by
  have h₀ := accounting h
  have h₁ := atLeastOne h
  have h₂ := atLeastTwo h i
  have h₃ : (group C i).card - 2 ≤ ∑ j, surplus C j :=
    single_le_sum (f := surplus C) (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [Nat.even_iff]
  unfold K at hr
  omega

theorem one_triple (h : ClassData C) (hr : d - K d ≤ r) (i j : Fin r)
    (hi : (group C i).card = 3) (hj : (group C j).card = 3) : i = j := by
  by_contra hij
  have h₀ := accounting h
  have h₁ := atLeastOne h
  have h₂ : ∑ k ∈ ({i,j} : Finset (Fin r)), surplus C k ≤ ∑ k, surplus C k :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have h₃ : 2 ≤ ∑ k, surplus C k := by simpa [hij,surplus,hi,hj] using h₂
  unfold K at hr
  omega

end Packing
end CriticalLattice
