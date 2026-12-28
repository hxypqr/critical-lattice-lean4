import CriticalLattice.Local

/-!
# Restriction to a good layer

The block sums surrounding a level are sufficient for restriction to
that level to commute with the harmonic equation. The assertion works
with any number of free coordinates and includes signed triples.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace CriticalLattice.Filtering
variable {d : ℕ} {u v : Point d → ℝ}

namespace Layer
abbrev Label (d : ℕ) := Point (d-K d)
variable (P : Direction d)

def level : Point d →+ Label d where
  toFun x i := ∑ j ∈ P.val.block i, P.val.sign j * x j
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add, sum_add_distrib]

def restrict (a : Label d) (u : Point d → ℝ) (x : Point d) :=
  if level P x = a then u x else 0

def delta (i : Fin (d-K d)) (s : Bool) : Label d :=
  Pi.single i (if s then 1 else -1)

theorem axis_apply (i : Fin (d-K d)) (j : Fin d) :
    level P (axis j) i = if j ∈ P.val.block i then P.val.sign j else 0 := by
  change (∑ k ∈ P.val.block i, P.val.sign k * axis j k) = _
  by_cases h : j ∈ P.val.block i
  · rw [sum_eq_single_of_mem j h, if_pos h]
    · simp [axis]
    intro k _ hne
    simp [axis,hne]
  · rw [if_neg h]
    apply sum_eq_zero
    intro k hk
    have hne : k ≠ j := by rintro rfl; contradiction
    simp [axis,hne]

theorem signed {i : Fin (d-K d)} {j : Fin d} (hj : j ∈ P.val.block i) (s : Bool) :
    level P (signedStep P s j) = delta i s := by
  ext k
  by_cases he : k = i
  · subst k
    have hu := P.val.unit j
    cases s <;> rcases hu with h|h <;>
      simp [signedStep, h, delta, axis_apply, hj]
  · have hm : j ∉ P.val.block k := fun h => disjoint_left.mp (P.val.disjoint k i he) h hj
    unfold signedStep
    split <;> simp [axis_apply, hm, delta, he]

def Good (a : Label d) (u : Point d → ℝ) : Prop :=
  ∀ (i : Fin (d-K d)) (s : Bool) (x : Point d),
    (level P x = a ∨ level P x + delta i s = a) →
      (blockGenerator P i s).avg u x = 0

variable {P} {a : Label d}

theorem kill (hg : Good P a u) (i : Fin (d-K d)) (s : Bool) :
    (blockGenerator P i s).avg (restrict P a u) = 0 := by
  funext x
  rw [Pi.zero_apply,block_formula]
  by_cases h : level P x + delta i s = a
  · rw [← hg i s x (.inr h), block_formula]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    simp only [restrict,map_add,signed P hj,h, if_true]
  · apply div_eq_zero_iff.mpr
    left
    apply sum_eq_zero
    intro j hj
    simp [restrict,signed P hj,h]

theorem block_sum_zero {i : Fin (d-K d)} {x : Point d}
    (hh : ∀ s, (blockGenerator P i s).avg u x = 0) :
    ∑ j ∈ P.val.block i, (u (x + axis j) + u (x - axis j)) = 0 := by
  have h (s) : ∑ j ∈ P.val.block i, u (x + signedStep P s j) = 0 := by
    specialize hh s
    rw [block_formula, div_eq_zero_iff] at hh
    exact hh.resolve_right (Nat.cast_ne_zero.mpr (card_pos.mpr (P.val.block_nonempty i)).ne')
  refine Eq.trans ?_ (show (∑ j ∈ P.val.block i, u (x + signedStep P true j)) +
    (∑ j ∈ P.val.block i, u (x + signedStep P false j)) = 0 by rw [h,h,add_zero])
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases P.val.unit j with he | he <;> simp [signedStep,he,sub_eq_add_neg,add_comm]

theorem harmonic (hu : Harmonic u) (hg : Good P a u) :
    Harmonic (restrict P a u) := by
  intro x
  let v := restrict P a u
  let w := if level P x = a then u else (0 : Point d → ℝ)
  have hw : Harmonic w := by
    unfold w
    split
    · exact hu
    · exact harmonic_const 0
  have he : v x = w x := by unfold w v restrict; split <;> rfl
  change ((2 : ℝ) * d) • v x = nbr v x
  rw [he, hw x]
  apply sub_eq_zero.mp
  let f := fun j => (w (x + axis j) + w (x - axis j)) -
    (v (x + axis j) + v (x - axis j))
  unfold nbr
  rw [← sum_sub_distrib]
  change ∑ j, f j = 0
  let B := univ.biUnion P.val.block
  have hz : ∀ j ∈ univ, j ∉ B → f j = 0 := by
    intro j _ hj
    have hj' : level P (axis j) = 0 := by
      ext i
      have hn : j ∉ P.val.block i := fun h => hj (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
      simp [axis_apply,hn]
    unfold f w v restrict
    simp only [map_add,map_sub,hj',add_zero,sub_zero]
    split <;> simp only [Pi.zero_apply,sub_self]
  rw [← sum_subset (show B ⊆ univ from subset_univ _) hz]
  unfold B
  rw [sum_biUnion (fun i _ j _ h => P.val.disjoint i j h)]
  apply sum_eq_zero
  intro i _
  have hw' (s) : (blockGenerator P i s).avg w x = 0 := by
    unfold w
    split
    · rename_i hh
      exact hg _ _ _ (.inl hh)
    · rw [map_zero]; rfl
  have hv' (s) : (blockGenerator P i s).avg v x = 0 := by
    unfold v
    rw [kill hg]; rfl
  unfold f
  rw [sum_sub_distrib, block_sum_zero hw', block_sum_zero hv', sub_self]

end Layer

end CriticalLattice.Filtering
