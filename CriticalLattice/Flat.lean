import CriticalLattice.Packing
import CriticalLattice.Counts

/-! The critical local inverse for unrestricted affine carriers. -/
noncomputable section
namespace CriticalLattice

open Finset
open scoped Classical
variable {d r : ℕ}

namespace Packing

def orientation (C : Fin d → Euclid r) (j : Fin d) : ℤ :=
  if ∃ i : Fin r, C j = e i then 1 else -1

variable {C : Fin d → Euclid r}

lemma orientation_unit (C : Fin d → Euclid r) (j) :
    orientation C j = 1 ∨ orientation C j = -1 := by
  unfold orientation
  split <;> simp

lemma on_group {i : Fin r} {j : Fin d} (hj : j ∈ group C i) :
    C j i = (orientation C j : ℝ) := by
  rcases mem_group.mp hj with he|he
  · rw [orientation, if_pos ⟨i,he⟩, he]
    simp [e]
  · have h : ¬ ∃ k : Fin r, C j = e k := by
      rintro ⟨k,hk⟩
      exact e_ne_neg k i (hk.symm.trans he)
    rw [orientation, if_neg h,he]
    simp [e]

lemma off_group (h : ClassData C) (hr : d - K d ≤ r) {i : Fin r} {j : Fin d}
    (hj : j ∉ group C i) : C j i = 0 := by
  by_cases h₀ : C j = 0
  · rw [h₀];rfl
  obtain ⟨k,hk⟩ := every_nonzero_used h hr h₀
  have hne : i ≠ k := by rintro rfl;exact hj hk
  rcases mem_group.mp hk with he|he <;> simp [he,e,hne]

lemma signed_coord (F : Normals d r) (h : ClassData (F ∘ e)) (hr : d - K d ≤ r)
    (x : Point d) (i : Fin r) :
    F (realPoint x) i =
      ((∑ j ∈ group (F ∘ e) i, orientation (F ∘ e) j * x j : ℤ) : ℝ) := by
  have hx : realPoint x = ∑ j, (x j : ℝ) • e j := by
    funext a
    rw [Finset.sum_apply]
    simp [e, Pi.single_apply, realPoint]
  rw [hx, map_sum, Finset.sum_apply]
  push_cast
  symm
  refine sum_subset_zero_on_sdiff (subset_univ _) ?_ ?_
  · intro j hj
    have h₀ := off_group h hr (mem_sdiff.mp hj).2
    simp only [Function.comp_apply] at h₀
    simp [h₀]
  · intro j hj
    have he := on_group hj
    simp only [Function.comp_apply] at he
    simp [he,mul_comm]

theorem signed_level (F : Normals d (d-K d)) (h : ClassData (F ∘ e)) (x : Point d) :
    ∃ P : Plane d, ∀ y : Point d, F (realPoint y) = F (realPoint x) ↔ P.Holds y := by
  let C := F ∘ e
  let P : Plane d :=
    { block := group C
      disjoint := disjoint C
      shape := shape h le_rfl
      oneTriple := one_triple h le_rfl
      sign := orientation C
      unit := orientation_unit C
      level := fun i => ∑ j ∈ group C i, orientation C j * x j }
  refine ⟨P,fun y => ?_⟩
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [signed_coord F h le_rfl y i,signed_coord F h le_rfl x i, Int.cast_inj]

end Packing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {u : Point d → E} {x : Point d} {F : Normals d r}

theorem normalized_classes (hd : 3 ≤ d) (hu : Harmonic u) (hx : u x ≠ 0)
    (hs : Function.Surjective F) (h : LocalFlat F u x) :
    ∃ T : Euclid r ≃ₗ[ℝ] Euclid r, Packing.ClassData ((T.toLinearMap.comp F) ∘ e) := by
  obtain ⟨T,hT⟩ := normalize F hs
  have hg : LocalFlat (T.toLinearMap.comp F) u x := by
    intro z hz he
    simp [h z hz he]
  exact ⟨T,hT,repeated_column hu hx hg,free_column hd hu hx hg⟩

/-- At a nonzero site, the support in a radius-two cube has affine dimension ≥ K.
At equality, even the entire candidate affine carrier is forced on the lattice. -/
theorem local_inverse (hd : 3 ≤ d) (hu : Harmonic u) (hx : u x ≠ 0)
    (hr : d - K d ≤ r) (hs : Function.Surjective F) (h : LocalFlat F u x) :
    r = d - K d ∧
      ∃ P : Plane d, ∀ y : Point d, F (realPoint y) = F (realPoint x) ↔ P.Holds y := by
  obtain ⟨T,hT⟩ := normalized_classes hd hu hx hs h
  have he : r = d-K d := Nat.le_antisymm (Packing.rank_bound hT) hr
  subst r
  obtain ⟨P,hP⟩ := Packing.signed_level _ hT x
  refine ⟨rfl,P,fun y => ?_⟩
  rw [← hP y]
  exact T.injective.eq_iff.symm

theorem affine_support_classification (hd : 3 ≤ d) (hu : Harmonic u) (hne : u ≠ 0)
    (hr : d - K d ≤ r) (hs : Function.Surjective F) (b : Euclid r)
    (hc : ∀ y, u y ≠ 0 → F (realPoint y) = b) :
    r = d - K d ∧
      (∃ P : Plane d, ∀ y : Point d, F (realPoint y) = b ↔ P.Holds y) ∧ SparseHarmonic u := by
  obtain ⟨x,hx⟩ : ∃ x, u x ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  have h : LocalFlat F u x := by
    intro z _ hz
    have hv := hc _ hz
    rw [realPoint_add,map_add,hc x hx] at hv
    exact add_left_cancel (hv.trans (add_zero _).symm)
  obtain ⟨he,P,hP⟩ := local_inverse hd hu hx hr hs h
  rw [hc x hx] at hP
  exact ⟨he,⟨P,hP⟩,hu,{P},fun y hy => ⟨P,mem_singleton_self _,(hP y).mp (hc y hy)⟩⟩

end CriticalLattice
