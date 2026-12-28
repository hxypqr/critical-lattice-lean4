import CriticalLattice.TailRemez

/-!
# From the quantitative approximation estimate to lower tails

The input is (th-approx) at reciprocal integer scales. We allow degree
at most m and enlarge the harmless factor R^((d+1)/2) to R^(d+1).
-/

noncomputable section
namespace CriticalLattice.Tails
open Finset Real Translation
open scoped Classical

variable {d m n R B L : ℕ} {p q u : Point d → ℝ}


def Approximation (d : ℕ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ L : ℕ, 1 ≤ L ∧
    ∀ K ≥ L, ∃ N : ℕ, ∀ R ≥ N, ∀ m r : ℕ,
    1 ≤ r → r ≤ m → L*m ≤ R →
      ∀ u : Point d → ℝ, lap^[r] u = 0 →
      ∀ M : ℝ, 0 ≤ M → (∀ x ∈ box d (2*R), |u x| ≤ M) →
      ∃ P : External.Poly d, P.totalDegree ≤ m ∧
        ∀ x ∈ box d (R/K),
          |u x - External.eval P x| ≤ (C/K)^m * C^r * (R:ℝ)^(d+1) * M

lemma polynomial_cost {J : ℕ} (hJ : 1 ≤ J)
    (hR : (8*J*(d+1)^2+1)*J ≤ R) :
    (R:ℝ)^(d+1) ≤ exp ((R/J:ℕ):ℝ) := by
  let m := R/J
  have hm : 8*J*(d+1)^2+1 ≤ m := (Nat.le_div_iff_mul_le hJ).mpr hR
  have hm1 : 1 ≤ m := by omega
  have h1 : (R:ℝ) ≤ 2*J*m := by
    have hr : R < (m+1)*J := lt_of_not_ge fun h =>
      (Nat.not_succ_le_self m) ((Nat.le_div_iff_mul_le hJ).mpr h)
    exact_mod_cast (show R ≤ 2*J*m by nlinarith [Nat.le_mul_of_pos_left J hm1])
  let x : ℝ := m/(2*(d+1:ℝ))
  have h2 : (R:ℝ) ≤ x*x := by
    refine h1.trans ?_
    have he : 8*(J:ℝ)*(d+1:ℝ)^2 ≤ m := by
      exact_mod_cast (show 8*J*(d+1)^2 ≤ m by omega)
    unfold x
    field_simp
    linarith only [he]
  have h3 : (R:ℝ) ≤ exp (x+x) := by
    rw [exp_add]
    have hx : x ≤ exp x := by linarith [add_one_le_exp x]
    exact h2.trans (mul_self_le_mul_self (by unfold x;positivity) hx)
  refine (pow_le_pow_left₀ (by positivity) h3 (d+1)).trans ?_
  rw [←exp_nat_mul,exp_le_exp]
  push_cast
  change _ ≤ (m:ℝ)
  unfold x
  exact le_of_eq (by field_simp;ring)

theorem local_of_approximation (h : Approximation d) : LocalApprox d := by
  intro A hA
  obtain ⟨C,hC,L,hL,h⟩ := h
  have hc : 0 < C := by linarith
  obtain ⟨T,hT⟩ := exists_nat_gt (C*C*exp (A+1))
  let K := L+T
  have hk : L ≤ K := Nat.le_add_right _ _
  have hk0 : 0 < (K:ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega : 0 < L) hk
  have hbase : C/K*C ≤ exp (-(A+1)) := by
    rw [div_mul_eq_mul_div,exp_neg,div_le_iff₀ hk0,←div_eq_inv_mul,
      le_div_iff₀ (exp_pos _)]
    exact hT.le.trans (Nat.cast_le.mpr (by unfold K;omega))
  obtain ⟨N,hN⟩ := h K hk
  refine ⟨K,hL.trans hk,fun J hJ => ⟨N+(8*J*(d+1)^2+1)*J,fun R hR r hr hr' u hu M hM hmax => ?_⟩⟩
  have hJ' := hL.trans (hk.trans hJ)
  let m := R/J
  have hrm : r ≤ m := (Nat.le_div_iff_mul_le hJ').mpr (by rwa [mul_comm])
  have hmr : L*m ≤ R := (Nat.mul_le_mul_right m (hk.trans hJ)).trans (Nat.mul_div_le _ _)
  obtain ⟨P,hP,herr⟩ := hN R (by omega) m r hr hrm hmr u hu M hM hmax
  refine ⟨P,hP,fun x hx => (herr _ hx).trans (mul_le_mul_of_nonneg_right ?_ hM)⟩
  have hc' : (C/K)^m*C^r ≤ exp (-(A+1))^m := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC hrm) (by positivity)).trans ?_
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) hbase _
  refine (mul_le_mul hc' (polynomial_cost (d:=d) hJ' (by omega))
    (by positivity) (by positivity)).trans ?_
  rw [←exp_nat_mul,←exp_add,exp_le_exp]
  change (m:ℝ) * _ + m ≤ -A * m
  exact le_of_eq (by ring)

theorem lower_of_approximation (hd : 3 ≤ d) (h : Approximation d)
    (hp : External.DiscreteRemez d) : LowerTails d :=
  lower_of_approx hd (local_of_approximation h) hp


end CriticalLattice.Tails
