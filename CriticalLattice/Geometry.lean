import Mathlib

/-! Exact critical-plane geometry and centered counting for the integer lattice. -/
noncomputable section
namespace CriticalLattice

open Finset
open scoped Classical

abbrev Point (d : ℕ) := Fin d → ℤ

def K (d : ℕ) := d / 2 + 1

theorem K_lt {d : ℕ} (h : 3 ≤ d) : K d < d := by unfold K; omega

def box (d R : ℕ) : Finset (Point d) :=
  Fintype.piFinset fun _ => Icc (-(R:ℤ)) (R:ℤ)

variable {d R S : ℕ}

@[simp] theorem mem_box {x : Point d} :
    x ∈ box d R ↔ ∀ j, -(R:ℤ) ≤ x j ∧ x j ≤ R := by
  simp [box, Fintype.mem_piFinset]

@[simp] theorem card_box : (box d R).card = (2*R+1)^d := by
  have h : (Icc (-(R:ℤ)) (R:ℤ)).card = 2*R+1 := by rw [Int.card_Icc]; omega
  simp [box, Fintype.card_piFinset, h]

theorem box_mono (h : R ≤ S) : box d R ⊆ box d S := by
  intro x hx
  rw [mem_box] at hx ⊢
  intro j
  specialize hx j
  omega

theorem add_box {x y : Point d} (hx : x ∈ box d R) (hy : y ∈ box d S) :
    x+y ∈ box d (R+S) := by
  rw [mem_box] at hx hy ⊢
  intro j
  rw [Pi.add_apply]
  specialize hx j
  specialize hy j
  omega

theorem box_exhaust (x : Point d) : ∃ R, x ∈ box d R := by
  refine ⟨∑ i, (x i).natAbs, mem_box.mpr (fun j => ?_)⟩
  have hh : (x j).natAbs ≤ ∑ i, (x i).natAbs :=
    single_le_sum (f := fun i => (x i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
  omega

/-- The number of signed blocks is d-K. They are disjoint pairs, with at most
one triple allowed when d is even. All ungrouped coordinates are free. -/
structure Plane (d : ℕ) where
  block : Fin (d - K d) → Finset (Fin d)
  disjoint : ∀ i j, i ≠ j → Disjoint (block i) (block j)
  shape : ∀ i, (block i).card = 2 ∨ (Even d ∧ (block i).card = 3)
  oneTriple : ∀ i j, (block i).card = 3 → (block j).card = 3 → i = j
  sign : Fin d → ℤ
  unit : ∀ j, sign j = 1 ∨ sign j = -1
  level : Fin (d - K d) → ℤ

namespace Plane

def Holds (P : Plane d) (x : Point d) : Prop :=
  ∀ i, ∑ j ∈ P.block i, P.sign j * x j = P.level i

variable (P : Plane d)

theorem block_nonempty (i) : (P.block i).Nonempty := by
  rw [← card_pos]
  rcases P.shape i with h|⟨_,h⟩ <;> omega

def pivot (i) := (P.block_nonempty i).choose

theorem pivot_mem (i) : P.pivot i ∈ P.block i := (P.block_nonempty i).choose_spec

theorem pivot_inj : Function.Injective P.pivot := by
  intro i j h
  by_contra hn
  exact disjoint_left.mp (P.disjoint i j hn) (P.pivot_mem i) (h.symm ▸ P.pivot_mem j)

def kept : Finset (Fin d) := (univ.image P.pivot)ᶜ

theorem card_kept (hd : 3 ≤ d) : P.kept.card = K d := by
  rw [kept, card_compl, card_image_of_injective _ P.pivot_inj, card_univ,
    Fintype.card_fin, Fintype.card_fin]
  have := K_lt hd
  omega

theorem kept_of_other {i j} (hb : j ∈ P.block i) (hne : j ≠ P.pivot i) : j ∈ P.kept := by
  rw [kept, mem_compl]
  rintro hj
  obtain ⟨l, _, rfl⟩ := mem_image.mp hj
  by_cases h : i = l
  · subst l
    exact hne rfl
  exact disjoint_left.mp (P.disjoint _ _ h) hb (P.pivot_mem l)

theorem determined {x y : Point d} (hx : P.Holds x) (hy : P.Holds y)
    (he : ∀ j ∈ P.kept, x j = y j) : x = y := by
  funext j
  by_cases hj : j ∈ P.kept
  · exact he j hj
  rw [kept, mem_compl, not_not] at hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  have h := (hx i).trans (hy i).symm
  rw [← add_sum_erase _ _ (P.pivot_mem i), ← add_sum_erase _ (fun j => P.sign j * y j)
    (P.pivot_mem i)] at h
  have hr : ∑ j ∈ (P.block i).erase (P.pivot i), P.sign j * x j =
      ∑ j ∈ (P.block i).erase (P.pivot i), P.sign j * y j := by
    refine sum_congr rfl ?_
    intro j hj
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hj
    rw [he _ (P.kept_of_other h₂ h₁)]
  rw [hr] at h
  have hsign : P.sign (P.pivot i) ≠ 0 := by
    rcases P.unit (P.pivot i) with h|h <;> simp [h]
  exact mul_left_cancel₀ hsign (add_right_cancel h)

/-- The projection proof is uniform over the base point and affine levels. -/
theorem box_count (hd : 3 ≤ d) (x : Point d) (R : ℕ) :
    ((box d R).filter fun z => P.Holds (x+z)).card ≤ (2*R+1)^K d := by
  let target : Finset (↥P.kept → ℤ) := Fintype.piFinset fun _ => Icc (-(R:ℤ)) (R:ℤ)
  have hcard : target.card = (2*R+1)^K d := by
    have h : (Icc (-(R:ℤ)) (R:ℤ)).card = 2*R+1 := by rw [Int.card_Icc]; omega
    simp [target, Fintype.card_piFinset, h, P.card_kept hd]
  rw [← hcard]
  refine card_le_card_of_injOn (fun z (j : ↥P.kept) => z j.val) ?_ ?_
  · intro z hz
    exact Fintype.mem_piFinset.mpr fun j =>
      mem_Icc.mpr (mem_box.mp (mem_filter.mp hz).1 j.val)
  · intro z hz w hw he
    apply add_left_cancel (a := x)
    apply P.determined (mem_filter.mp hz).2 (mem_filter.mp hw).2
    intro j hj
    exact congrArg (x j + ·) (congrFun he ⟨j,hj⟩)

end Plane

def Covered (planes : Finset (Plane d)) (x : Point d) : Prop := ∃ P ∈ planes, P.Holds x

theorem covered_count (hd : 3 ≤ d) (planes : Finset (Plane d)) (x : Point d) (R : ℕ) :
    ((box d R).filter fun z => Covered planes (x+z)).card ≤ planes.card * (2*R+1)^K d := by
  apply le_trans _ (card_biUnion_le_card_mul planes
    (fun P => (box d R).filter fun z => P.Holds (x+z)) _ (fun P _ => P.box_count hd x R))
  apply card_le_card
  intro z hz
  obtain ⟨hb,P,hP,h⟩ := mem_filter.mp hz
  exact mem_biUnion.mpr ⟨P,hP,mem_filter.mpr ⟨hb,h⟩⟩

theorem exists_hole (hd : 3 ≤ d) (planes : Finset (Plane d)) (x : Point d) :
    ∃ z ∈ box d planes.card, ¬ Covered planes (x+z) := by
  by_contra! h
  have c := covered_count hd planes x planes.card
  rw [filter_true_of_mem h, card_box] at c
  let s := 2*planes.card + 1
  have hmul : planes.card * s ^ K d < s ^ (K d + 1) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (by unfold s; omega) (by unfold s; positivity)
  exact (hmul.trans_le (Nat.pow_le_pow_right (by unfold s; omega) (K_lt hd))).not_ge c

end CriticalLattice
