import CriticalLattice.TailPropagation
import CriticalLattice.TailDensity

/-!
# Lower tails from local polynomial approximation

Only a fixed exponential accuracy in the degree is needed, with the
relative cube size depending on that accuracy. The polynomial degree
is a small fixed fraction of the ambient radius.
-/

noncomputable section
namespace CriticalLattice.Tails
open Finset Real Translation
open scoped Classical

variable {d m n R B L : ℕ} {p q u : Point d → ℝ}


/-- The linear-degree regime of the local approximation estimate
(th-approx). For each accuracy exponent A, choose the small cube, and
then the degree scale J. The threshold radius may depend on both. -/
def LocalApprox (d : ℕ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ K : ℕ, 1 ≤ K ∧ ∀ J ≥ K, ∃ N : ℕ,
    ∀ R ≥ N, ∀ r : ℕ, 1 ≤ r → J*r ≤ R →
      ∀ u : Point d → ℝ, lap^[r] u = 0 →
      ∀ M : ℝ, 0 ≤ M → (∀ x ∈ box d (2*R), |u x| ≤ M) →
      ∃ P : External.Poly d, P.totalDegree ≤ R/J ∧
        ∀ x ∈ box d (R/K), |u x - External.eval P x| ≤ exp (-A*(R/J:ℕ))*M

lemma remez_error {D a : ℝ} (hd : 1 ≤ D) (h : D*m ≤ a*R)
    (hm : 1 ≤ m) (h' : (R:ℝ) ≤ 2*B*m) (hB : 0 < (B:ℝ))
    {H M : ℝ} (hH : 0 ≤ H) (hM : 0 ≤ M) :
    exp (D*m)*(H + exp (-(D+2)*m)*M) + exp (-(D+2)*m)*M ≤
      exp (a*R)*H + exp (-(1/(2*B))*R)*M := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : exp (-(D+2)*m) ≤ exp (D*m)*exp (-(D+2)*m) := by
    rw [←exp_add,exp_le_exp]; nlinarith
  have h2 : 2*(exp (D*m)*exp (-(D+2)*m)) ≤ exp (-(1/(2*B))*R) := by
    refine (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ exp (m:ℝ) by
      linarith [add_one_le_exp (m:ℝ)]) (by positivity)).trans ?_
    rw [←exp_add,←exp_add,exp_le_exp]
    field_simp
    linarith
  linarith only [mul_le_mul_of_nonneg_right (exp_le_exp.mpr h) hH,
    mul_le_mul_of_nonneg_right h1 hM,mul_le_mul_of_nonneg_right h2 hM]

theorem weak_of_approx (ha : LocalApprox d) (hp : External.DiscreteRemez d) :
    WeakRemez d := by
  intro a hapos
  obtain ⟨D,hD,hbound⟩ := polynomial_bound hp
  obtain ⟨K,hK,hk⟩ := ha (D+2) (by linarith)
  have hγ := gamma_pos d
  obtain ⟨T,hT⟩ := exists_nat_gt (max (D/a) (2^(d+1)/gamma d))
  have ht1 := (le_max_left _ _).trans_lt hT
  have ht2 := (le_max_right _ _).trans_lt hT
  have ht : 0 < T := by
    exact_mod_cast (lt_trans (by positivity : (0:ℝ) < _) ht2)
  let J := K*T
  have hj : 0 < J := Nat.mul_pos hK ht
  have hk' : K ≤ J := Nat.le_mul_of_pos_right _ ht
  obtain ⟨N,hN⟩ := hk J hk'
  refine ⟨1/(2*J), by positivity,J,N+J,hj,fun R hR r hr hr' u hu H M hH hM hh hm => ?_⟩
  let s := (box d R).filter fun x => |u x| ≤ H
  have hs : (box d R).card ≤ 2*s.card := by
    have h := Finset.card_filter_add_card_filter_not (s:=box d R) (fun x => |u x| ≤ H)
    simp only [not_le] at h
    unfold s
    omega
  obtain ⟨y,hy,hy'⟩ := dense_cube (Nat.div_le_self R K) s (filter_subset _ _) hs
  have htr : lap^[r] (fun x => u (x+y)) = 0 := by rw [lap_tr,hu];rfl
  obtain ⟨P,hP,herr⟩ := hN R (by omega) r hr hr' _ htr M hM
    (fun x hx => hm _ (box_mono (by omega) (add_box hx hy)))
  let m := R/J
  let B := R/K
  have hm1 : 1 ≤ m := (Nat.le_div_iff_mul_le hj).mpr (by omega)
  have hm2 : m*J ≤ R := Nat.div_mul_le_self _ _
  have hB : 1 ≤ B := (Nat.le_div_iff_mul_le hK).mpr (by omega)
  have h2 : m*T ≤ B := (Nat.le_div_iff_mul_le hK).mpr
    (by rw [mul_right_comm,mul_assoc]; exact hm2)
  have h3 : (m:ℝ) ≤ gamma d * B / 2^(d+1) := by
    have h2' : (m:ℝ)*T ≤ B := by exact_mod_cast h2
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left ((div_lt_iff₀ hγ).mp ht2).le
      (Nat.cast_nonneg m),mul_le_mul_of_nonneg_left h2' hγ.le]
  let E := exp (-(D+2)*m)*M
  have he : 0 ≤ E := by unfold E; positivity
  have hgood (x) (hx : x ∈ (box d B).filter fun w => w+y ∈ s) :
      |External.eval P x| ≤ H+E := by
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    have hb := (mem_filter.mp hx').2
    have he' : |u (x+y) - External.eval P x| ≤ E := herr x hx
    rw [abs_le] at he' hb ⊢
    constructor <;> linarith
  have hp' := hbound B hB _ (filter_subset _ _) hy' m h3 P hP (H+E)
    (add_nonneg hH he) hgood
  have hr2 : (R:ℝ) ≤ 2*J*m := by
    have h4 : R < (m+1)*J := lt_of_not_ge fun h =>
      (Nat.not_succ_le_self m) ((Nat.le_div_iff_mul_le hj).mpr h)
    exact_mod_cast (show R ≤ 2*J*m by nlinarith [Nat.le_mul_of_pos_left J hm1])
  have hr3 : D*m ≤ a*R := by
    have h4 : (m:ℝ)*T ≤ R := by exact_mod_cast h2.trans (Nat.div_le_self R K)
    linarith only [mul_le_mul_of_nonneg_left ((div_lt_iff₀ hapos).mp ht1).le
      (Nat.cast_nonneg m), mul_le_mul_of_nonneg_left h4 hapos.le]
  have hfin := remez_error hD hr3 hm1 hr2 (by positivity) hH hM
  refine ⟨y,hy,fun x hx => ?_⟩
  have hx' : x ∈ box d B := box_mono (Nat.div_le_div_left hk' hK) hx
  have hxp := hp' x hx'
  have he' : |u (x+y) - External.eval P x| ≤ E := herr x hx'
  refine le_trans ?_ hfin
  change _ ≤ exp (D*m)*(H+E)+E
  rw [abs_le] at he' hxp ⊢
  constructor <;> linarith only [he'.1,he'.2,hxp.1,hxp.2]

theorem lower_of_approx (hd : 3 ≤ d) (ha : LocalApprox d) (hp : External.DiscreteRemez d) :
    LowerTails d :=
  lower_of_weak hd (weak_of_approx ha hp)


end CriticalLattice.Tails
