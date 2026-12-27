import CriticalLattice.Pairs

noncomputable section
namespace CriticalLattice.Example
open Finset
open scoped Classical
variable {d R : ℕ} {α : ℝ}

lemma one_axis (α : ℝ) (h : 2 ≤ α) :
    ∃ u : Point 1 → ℝ, Eigen u α ∧ ∀ x, u x ≠ 0 := by
  let t := Real.sqrt (α^2-4)
  have ht : t^2 = α^2-4 := Real.sq_sqrt (by nlinarith)
  have ht' : 0 ≤ t := Real.sqrt_nonneg _
  let ρ := (α+t)/2
  have hr : 0 < ρ := by unfold ρ;linarith
  have heq : α = ρ + ρ⁻¹ := by
    field_simp
    unfold ρ
    nlinarith
  refine ⟨fun x => ρ ^ x 0,?_,fun x => zpow_ne_zero _ hr.ne'⟩
  intro x
  rw [Fin.sum_univ_one]
  simp only [Pi.add_apply,Pi.sub_apply,axis,Pi.single_eq_same]
  rw [zpow_add₀ hr.ne',zpow_sub₀ hr.ne',zpow_one,heq,div_eq_mul_inv]
  ring

lemma two_axes (α : ℝ) (h : 4 ≤ α) :
    ∃ u : Point 2 → ℝ, Eigen u α ∧ ∀ x, u x ≠ 0 := by
  obtain ⟨u,hu,hv⟩ := one_axis (α-2) (by linarith)
  refine ⟨up u,?_,fun x => hv _⟩
  intro x
  rw [Fin.sum_univ_succ]
  simp only [up, drop_add,drop_sub,drop_axis_zero,drop_axis_succ,add_zero,sub_zero]
  rw [← hu]
  ring

lemma all_active {u : Point d → ℝ} (h : ∀ x, u x ≠ 0) (R : ℕ) :
    (active u R).card = (2*R+1)^d := by
  rw [active,filter_true_of_mem (fun x _ => h x),card_box]

theorem examples (d : ℕ) (hd : 0 < d) (α : ℝ) (hα : 4 ≤ α) :
    ∃ u : Point d → ℝ, Eigen u α ∧ ∀ R, (active u R).card = (2*R+1)^K d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 => omega
    | 1 =>
      obtain ⟨u,hu,hv⟩ := one_axis α (by linarith)
      exact ⟨u,hu,all_active hv⟩
    | 2 =>
      obtain ⟨u,hu,hv⟩ := two_axes α hα
      exact ⟨u,hu,all_active hv⟩
    | d+3 =>
      obtain ⟨u,hu,hv⟩ := ih (d+1) (by omega) (by omega)
      refine ⟨double u,lift_pair hu,fun R => ?_⟩
      rw [double_count,hv,show K (d+3) = K (d+1)+1 by unfold K;omega,pow_succ']

theorem sharp_support (hd : 3 ≤ d) :
    ∃ u : Point d → ℝ, Harmonic u ∧ ∀ R, (active u R).card = (2*R+1)^K d := by
  have h : 4 ≤ (2:ℝ)*d := by
    have : (3:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨u,hu,hv⟩ := examples d (by omega) _ h
  exact ⟨u,hu,hv⟩

end CriticalLattice.Example
