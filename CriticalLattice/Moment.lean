import Mathlib

/-! The determinant pruning step in the moment argument. The columns of W
can be arbitrary integral tests. The coefficients need not be real or have
a common sign. We use the elementary Leibniz bound, which costs O(n log n)
in the logarithm. -/
noncomputable section
namespace CriticalLattice.Moments
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma determinant_bound {A : Matrix ι ι ℂ} {H : ℝ} (hh : 0 ≤ H)
    (ha : ∀ i j, ‖A i j‖ ≤ H) :
    ‖A.det‖ ≤ ((Fintype.card ι:ℝ) * H)^(Fintype.card ι) := by
  rw [Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  have aux (σ : Equiv.Perm ι) :
      ‖((↑(Equiv.Perm.sign σ):ℤ):ℂ) * ∏ i, A (σ i) i‖ ≤ H^(Fintype.card ι) := by
    rw [norm_mul,norm_prod,Complex.norm_intCast]
    have h1 : |((↑(Equiv.Perm.sign σ):ℤ):ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
    rw [h1,one_mul]
    simpa using prod_le_prod (s:=univ) (f:=fun i => ‖A (σ i) i‖)
      (g:=fun _ => H) (fun _ _ => norm_nonneg _) (fun i _ => ha _ _)
  apply (sum_le_sum (fun σ _ => aux σ)).trans
  rw [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow (Fintype.card ι))
    (pow_nonneg hh _)

theorem product_bound (W : Matrix ι ι ℤ) (hW : W.det ≠ 0)
    (b : ι → ℂ) {H : ℝ} (hh : 0 ≤ H)
    (htest : ∀ i j, ‖∑ k, (W k i:ℂ) * b k * (W k j:ℂ)‖ ≤ H) :
    (∏ i, ‖b i‖) ≤ ((Fintype.card ι:ℝ) * H)^(Fintype.card ι) := by
  let V := (Int.castRingHom ℂ).mapMatrix W
  have hv : ∀ i j, ‖(Vᵀ * diagonal b * V) i j‖ ≤ H := by
    intro i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.transpose_apply]
    exact htest i j
  have he := determinant_bound hh hv
  rw [det_mul,det_mul,det_transpose,det_diagonal,norm_mul,norm_mul,norm_prod] at he
  have hn : 1 ≤ ‖V.det‖ := by
    unfold V
    rw [← RingHom.map_det]
    change 1 ≤ ‖(W.det:ℂ)‖
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hW
  apply le_trans _ he
  exact le_trans (le_mul_of_one_le_left (by positivity) hn)
    (le_mul_of_one_le_right (by positivity) hn)

/-- If every coefficient on D has norm at least t and the product
tests cost at most t B / card D, at most half can exceed t B². -/
theorem prune (W : Matrix ι ι ℤ) (hW : W.det ≠ 0)
    (b : ι → ℂ) {t B H : ℝ} (ht : 0 < t) (hb : 1 < B) (hh : 0 ≤ H)
    (hc : (Fintype.card ι:ℝ) * H ≤ t * B)
    (hlarge : ∀ i, t ≤ ‖b i‖)
    (htest : ∀ i j, ‖∑ k, (W k i:ℂ) * b k * (W k j:ℂ)‖ ≤ H) :
    2 * #{i | t * B^2 < ‖b i‖} ≤ Fintype.card ι := by
  have hbp : 0 < B := by linarith
  let D (i : ι) := t * B^2 < ‖b i‖
  have hl (i : ι) : t * (if D i then B^2 else 1) ≤ ‖b i‖ := by
    split
    next h => exact le_of_lt h
    next => simpa using hlarge i
  have he := (prod_le_prod (s:=univ) (f:=fun i => t * (if D i then B^2 else 1))
    (fun i _ => by split <;> positivity) (fun i _ => hl i)).trans
      ((product_bound W hW b hh htest).trans (pow_le_pow_left₀ (by positivity) hc _))
  rw [prod_mul_distrib,prod_const,card_univ,
    ← Finset.prod_filter D (fun _ => B^2),prod_const,← pow_mul,mul_pow] at he
  exact (pow_le_pow_iff_right₀ hb).mp ((mul_le_mul_iff_right₀ (pow_pos ht _)).mp he)

end CriticalLattice.Moments
