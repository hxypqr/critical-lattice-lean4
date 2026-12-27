import CriticalLattice.Bank
import CriticalLattice.PositiveLiouville

/-! The Gaussian-window counting target and the reduction of the
fixed-level proposition to that target in the even dimension. -/
noncomputable section
open Finset Real
open scoped Classical
namespace CriticalLattice.Filtering
variable {d : ℕ}

/-- Equation (greg), with H allowed to be any upper bound on log growth.
The radius R can be chosen arbitrarily large. Only the nonconstant case
with a known negative site and the critical upper count is needed. -/
def WindowCount (d : ℕ) : Prop :=
  ∀ u : Point d → ℝ, Harmonic u → ZeroType u → SmallLowerSet u 0 →
    (∃ x, u x < 0) → (∃ x, u x ≠ u 0) →
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ R ≥ N, ∀ H : ℝ, 0 < H →
      (∀ x ∈ box d R, |u x| ≤ exp H) →
      c*(R:ℝ)^d ≤ (((box d (2*R)).filter fun x => u x < 0).card:ℝ) * H^(d-K d)

theorem gaussian_of_windows (hd : 3 ≤ d) (hw : WindowCount d) : Gaussian d := by
  intro u b hu hz hb
  let v := u - fun _ => b
  have hv : Harmonic v := hu.sub (harmonic_const b)
  have htv : ZeroType v := hz.sub (zeroType_const b)
  have hcount : SmallLowerSet v 0 := by
    simpa only [SmallLowerSet,v,Pi.sub_apply,sub_neg] using hb
  refine ⟨u 0,?_⟩
  by_contra hnc
  have hn : ∃ x, v x ≠ v 0 := by
    by_contra! h
    exact hnc (funext fun x => sub_left_inj.mp (show u x - b = u 0 - b from h x))
  have hneg : ∃ x, v x < 0 := by
    by_contra! h
    obtain ⟨x,hx⟩ := hn
    exact hx (congrFun (Liouville.nonnegative_constant hv h) x)
  obtain ⟨c,hc,hw⟩ := hw _ hv htv hcount hneg hn
  obtain ⟨A,L,hL⟩ := hcount
  let B : ℝ := A * (2:ℝ)^K d
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨ε,hε,he⟩ := exists_between (lt_min zero_lt_one
    (div_pos hc (show 0 < B+1 by linarith)))
  have h₁ : B*ε^(d-K d) < c := by
    have hpow : ε^(d-K d) ≤ ε := pow_le_of_le_one hε.le (lt_min_iff.mp he).1.le
      (Nat.sub_pos_of_lt (K_lt hd)).ne'
    have hm := (lt_div_iff₀ (show 0 < B+1 by linarith)).mp (lt_min_iff.mp he).2
    linarith [mul_le_mul_of_nonneg_left hpow hB]
  obtain ⟨M,hM⟩ := htv ε hε
  obtain ⟨R,hR,hr⟩ := hw (M+L+1)
  have hr₀ : 0 < R := by omega
  have hs := hr (ε*R) (by positivity) (by simpa only [Real.norm_eq_abs] using hM R (by omega))
  have hcard : (((box d (2*R)).filter fun x => v x < 0).card:ℝ) ≤ B*(R:ℝ)^K d := by
    unfold B
    rw [mul_assoc,← mul_pow]
    exact_mod_cast hL (2*R) (by omega)
  have bad : c*(R:ℝ)^d ≤ B*ε^(d-K d)*(R:ℝ)^d := by
    refine hs.trans ((mul_le_mul_of_nonneg_right hcard (by positivity :
      0 ≤ (ε*(R:ℝ))^(d-K d))).trans_eq ?_)
    rw [mul_pow,show B*(R:ℝ)^K d*(ε^(d-K d)*(R:ℝ)^(d-K d)) =
      B*ε^(d-K d)*((R:ℝ)^K d*(R:ℝ)^(d-K d)) by ring,
      ← pow_add,Nat.add_sub_of_le (K_lt hd).le]
  exact h₁.not_ge ((mul_le_mul_iff_left₀ (by positivity : 0 < (R:ℝ)^d)).mp bad)

theorem forward_even (hd : 3 ≤ d) (hsep : Separated d) (hp : UniformPower (bank d))
    (ha : AmplificationInput d) (ht : LowerTails d) (hw : WindowCount d) :
    RealFixedForward d ∧ RealMovingForward d :=
  both_forward hd hsep hp ha ht (gaussian_of_windows hd hw)

end CriticalLattice.Filtering
