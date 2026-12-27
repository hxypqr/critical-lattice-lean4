import CriticalLattice.Harmonic

/-! The fixed-order inversion argument in Section 10. We use a local
variance inequality in place of convergence of the lazy walk kernel. -/
noncomputable section
open Finset Real
namespace CriticalLattice.Filtering
variable {d : ℕ} {u : Point d → ℝ}

theorem translate (hu : Harmonic u) (z : Point d) :
    Harmonic (fun x => u (x+z)) := by
  intro x
  simp only [hu (x+z),add_right_comm x z, add_sub_right_comm x z]

def nbr (v : Point d → ℝ) (x : Point d) :=
  ∑ i, (v (x+axis i) + v (x-axis i))

theorem variance (hu : Harmonic u) (x : Point d) :
    nbr (fun y => (u y)^2) x - 2*d*(u x)^2 =
      nbr (fun y => (u y-u x)^2) x := by
  have hh : (2:ℝ)*d*u x = nbr u x := hu x
  have hi (y : Point d) : (u y - u x)^2 = (u y)^2 - 2*u x*u y + (u x)^2 := by ring
  have he : nbr (fun y => (u y-u x)^2) x =
      nbr (fun y => (u y)^2) x - 2*u x*nbr u x + 2*d*(u x)^2 := by
    unfold nbr
    simp only [hi]
    have hc : 2*(d:ℝ)*(u x)^2 = ∑ _i : Fin d, 2*(u x)^2 := by simp; ring
    rw [hc,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he,← hh]
  ring

theorem submean (hu : Harmonic u) (x : Point d) :
    2*d*(u x)^2 ≤ nbr (fun y => (u y)^2) x := by
  rw [← sub_nonneg,variance hu]
  exact sum_nonneg fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem local_variance (hu : Harmonic u) (x z : Point d) (hz : Walk 1 z) :
    (u (x+z) - u x)^2 ≤ nbr (fun y => (u y)^2) x - 2*d*(u x)^2 := by
  rw [variance hu]
  let f := fun y => (u y-u x)^2
  have hb (i : Fin d) : f (x+axis i) + f (x-axis i) ≤ nbr f x :=
    single_le_sum (f:=fun j => f (x+axis j)+f (x-axis j))
      (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ i)
  cases hz with
  | step h i =>
    cases h
    simpa only [zero_add] using (le_add_of_nonneg_right (sq_nonneg _)).trans (hb i)
  | back h i =>
    cases h
    rw [zero_sub,← sub_eq_add_neg]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (hb i)
  | wait h =>
    cases h
    simp only [add_zero,sub_self,sq,zero_mul]
    exact sum_nonneg fun i _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- Variance gained in n steps. The square of a first difference is
subharmonic, so its initial value is charged at every step. -/
theorem gradient (hd : 0 < d) (hu : Harmonic u) (z : Point d) (hz : Walk 1 z)
    (n : ℕ) (x : Point d) {M : ℝ} (hb : ∀ y ∈ box d n, |u (x+y)| ≤ M) :
    2*d*(u x)^2 + n*(u (x+z)-u x)^2 ≤ 2*d*M^2 := by
  let D : ℝ := 2*d
  have hD : 0 < D := by unfold D; positivity
  let v : Point d → ℝ := fun y => u (y+z)-u y
  have hv : Harmonic v := (translate hu z).sub hu
  induction n generalizing x with
  | zero =>
    have hx : |u x| ≤ M := by simpa using hb 0 (by simp)
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2) hD.le
  | succ n ih =>
    have aux (w : Point d) (hw : Walk 1 w) :
        D*(u (x+w))^2 + n*(v (x+w))^2 ≤ D*M^2 := by
      apply ih
      intro y hy
      rw [add_assoc]
      exact hb _ (box_mono (by omega) (add_box hw.in_box hy))
    have hs : D*nbr (fun y => (u y)^2) x + n*nbr (fun y => (v y)^2) x ≤ D*(D*M^2) := by
      unfold nbr
      have hc : D*(D*M^2) = ∑ _ : Fin d, (D*M^2+D*M^2) := by simp [D]; ring
      rw [hc,mul_sum,mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      have hp := aux _ (Walk.nil.step i)
      have hm := aux _ (Walk.nil.back i)
      rw [zero_add] at hp
      rw [zero_sub,← sub_eq_add_neg] at hm
      linarith only [hp,hm]
    have ha := mul_le_mul_of_nonneg_left (submean hv x) (Nat.cast_nonneg n)
    have hh : (v x)^2 ≤ nbr (fun y => (u y)^2) x - D*(u x)^2 := local_variance hu x z hz
    change D*(u x)^2 + ((n+1:ℕ):ℝ)*(v x)^2 ≤ D*M^2
    apply (mul_le_mul_iff_right₀ hD).mp
    rw [Nat.cast_succ]
    change (n:ℝ)*(D*(v x)^2) ≤ _ at ha
    linarith only [hs,ha,mul_le_mul_of_nonneg_left hh hD.le]

end CriticalLattice.Filtering
