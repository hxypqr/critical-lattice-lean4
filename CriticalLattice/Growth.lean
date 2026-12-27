import CriticalLattice.Harmonic

/-! A nearest-neighbour growth lemma and rigidity on uniformly perforated supports. -/
noncomputable section
namespace CriticalLattice
open Finset
open scoped Classical

variable {d n m R : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {u : Point d → E}

/-- Deficit at each neighbour is at most 2d times the deficit at the centre. -/
theorem Harmonic.step_deficit (hu : Harmonic u) (x : Point d) (M : ℝ)
    (hb : ∀ i : Fin d, ‖u (x+axis i)‖ ≤ M ∧ ‖u (x-axis i)‖ ≤ M) (j : Fin d) :
    M - ‖u (x+axis j)‖ ≤ 2*d * (M - ‖u x‖) ∧
    M - ‖u (x-axis j)‖ ≤ 2*d * (M - ‖u x‖) := by
  let a := fun i : Fin d => ‖u (x+axis i)‖ + ‖u (x-axis i)‖
  have hsum : (2:ℝ)*d*‖u x‖ ≤ ∑ i, a i := by
    rw [← Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)*d), ← norm_smul, hu x]
    exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => norm_add_le _ _)
  have hdef : 2*M - a j ≤ ∑ i, (2*M - a i) :=
    single_le_sum (f:= fun i => 2*M-a i) (fun i _ => by
      dsimp [a]
      linarith [(hb i).1,(hb i).2]) (mem_univ j)
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hdef
  have h : 2*M - a j ≤ 2*d*(M-‖u x‖) := by linarith
  dsimp [a] at h
  constructor <;> linarith [(hb j).1, (hb j).2]

theorem Harmonic.walk_deficit (hd : 3 ≤ d) (hu : Harmonic u)
    (x : Point d) (M : ℝ) {z : Point d} (w : Walk n z)
    (hb : ∀ a ∈ box d n, ‖u (x+a)‖ ≤ M) :
    M - ‖u (x+z)‖ ≤ ((2:ℝ)*d)^n * (M - ‖u x‖) := by
  have hD : (1:ℝ) ≤ 2*d := by
    have : (3:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have ha (n) (z : Point d) (w : Walk n z)
      (h : ∀ a ∈ box d (n+1), ‖u (x+a)‖ ≤ M) (i : Fin d) :
      ‖u (x+z+axis i)‖ ≤ M ∧ ‖u (x+z-axis i)‖ ≤ M := by
    rw [add_assoc, add_sub_assoc]
    exact ⟨h _ (w.step i).in_box, h _ (w.back i).in_box⟩
  induction w with
  | nil => simp
  | step w i ih =>
    rw [← add_assoc, pow_succ', mul_assoc]
    exact ((hu.step_deficit _ _ (ha _ _ w hb) i).1).trans
      (mul_le_mul_of_nonneg_left (ih fun a h => hb a (box_mono (Nat.le_succ _) h)) (by positivity))
  | back w i ih =>
    rw [← add_sub_assoc, pow_succ', mul_assoc]
    exact ((hu.step_deficit _ _ (ha _ _ w hb) i).2).trans
      (mul_le_mul_of_nonneg_left (ih fun a h => hb a (box_mono (Nat.le_succ _) h)) (by positivity))
  | wait w ih =>
    have h : 0 ≤ M - ‖u x‖ := sub_nonneg.mpr (by simpa using hb 0 (by simp; intro; positivity))
    exact (ih fun a h => hb a (box_mono (Nat.le_succ _) h)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD (Nat.le_succ _)) h)

/-- A zero accessible in n steps forces growth nearby, with a uniform gain. -/
theorem Harmonic.escape (hd : 3 ≤ d) (hu : Harmonic u) (x : Point d)
    (hx : 0 < ‖u x‖) {z : Point d} (w : Walk n z) (hz : u (x+z) = 0) :
    ∃ a ∈ box d n, (1+1/((2:ℝ)*d)^n)*‖u x‖ < ‖u (x+a)‖ := by
  by_contra! h
  have hD : 0 < ((2:ℝ)*d)^n := by
    have : 0 < d := by omega
    positivity
  have h' := hu.walk_deficit hd x _ w h
  let D := ((2:ℝ)*d)^n
  rw [hz, norm_zero, sub_zero] at h'
  have he : D * ((1+1/D)*‖u x‖ - ‖u x‖) = ‖u x‖ := by
    have : D ≠ 0 := hD.ne'
    field_simp
    ring
  have hc : (1+1/D)*‖u x‖ ≤ ‖u x‖ := h'.trans_eq he
  have h₁ : 0 < 1 / D := one_div_pos.mpr hD
  nlinarith

end CriticalLattice
