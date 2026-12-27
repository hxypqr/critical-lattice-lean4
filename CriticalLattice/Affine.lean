import CriticalLattice.Peel
import CriticalLattice.Flat

/-! Multiplication by an affine function and equations on finite parallel layers. -/
noncomputable section
namespace CriticalLattice.Translation
open Finset
open scoped Classical

variable {d n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I H : Type*} [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]
variable {a : I → Point d} {c : I → ℝ} {s : Finset I} {u : Point d → E}
  {φ : Point d →+ H}

theorem iterate_add (a : I → Point d) (c : I → ℝ) (s : Finset I)
    (n : ℕ) (u v : Point d → E) :
    (op a c s)^[n] (u+v) = (op a c s)^[n] u + (op a c s)^[n] v := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Function.iterate_succ_apply',ih, op_add]

def mult (L : Point d →+ ℝ) (b : ℝ) (u : Point d → E) : Point d → E :=
  fun x => (L x - b) • u x

lemma mult_commutator (a : I → Point d) (c : I → ℝ) (s : Finset I)
    (L : Point d →+ ℝ) (b : ℝ) (u : Point d → E) :
    op a c s (mult L b u) =
      mult L b (op a c s u) + op a (fun i => c i * L (a i)) s u := by
  funext x
  simp only [op,mult,map_add,Pi.add_apply,smul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_smul,smul_smul,← add_smul]
  congr 1
  ring

theorem mult_power (h : (op a c s)^[n] u = 0) (L : Point d →+ ℝ) (b : ℝ) :
    (op a c s)^[n+1] (mult L b u) = 0 := by
  induction n generalizing u with
  | zero =>
    simp only [Function.iterate_zero_apply] at h
    have hz : mult L b (0 : Point d → E) = 0 := by funext x; simp [mult]
    rw [h, hz, Function.iterate_one, op_zero]
  | succ n ih =>
    have h' := h
    rw [Function.iterate_succ_apply] at h'
    rw [Function.iterate_succ_apply, mult_commutator, iterate_add, ih h', zero_add]
    rw [(op_comm a a c (fun i => c i * L (a i)) s s).iterate_left (n+1) u,h,op_zero]

omit [IsOrderedAddMonoid H] in
lemma last_iterate (h : (op a c s)^[n] u = 0) (hu : u ≠ 0)
    (S : Finset H) (hl : Layers φ u S) :
    ∃ (v : Point d → E) (T : Finset H), v ≠ 0 ∧ Layers φ v T ∧ op a c s v = 0 := by
  induction n generalizing u S with
  | zero => exact (hu h).elim
  | succ n ih =>
    by_cases he : op a c s u = 0
    · exact ⟨u,S,hu,hl,he⟩
    obtain ⟨T,hT⟩ := layers_op φ hl a c s
    rw [Function.iterate_succ_apply] at h
    exact ih h he T hT

end CriticalLattice.Translation
