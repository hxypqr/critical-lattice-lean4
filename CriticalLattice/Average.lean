import CriticalLattice.Variance

/-! Positive translation filters on harmonic functions of bounded type. -/
noncomputable section
open Finset Real
namespace CriticalLattice.Filtering

def X {d : ℕ} (a : ℝ) (u : Point d → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, ∀ x ∈ box d R, |u x| ≤ C * exp (a*R)

def cutoff (d : ℕ) := log 2 / (32*d : ℝ)

variable {d : ℕ} {u v : Point d → ℝ} {a b : ℝ}

theorem cutoff_pos (hd : 0 < d) : 0 < cutoff d :=
  div_pos (log_pos (by norm_num)) (by positivity)

theorem X.mono (h : X a u) (hab : a ≤ b) : X b u := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun R x hx => (h R x hx).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (by positivity))) hC.le)⟩

theorem X.sub (hu : X a u) (hv : X a v) : X a (u-v) := by
  obtain ⟨C,hC,hu⟩ := hu
  obtain ⟨D,hD,hv⟩ := hv
  refine ⟨C+D,add_pos hC hD,fun R x hx => ?_⟩
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (hu R x hx) (hv R x hx))

theorem X.of_eventual (_ha : 0 < a)
    (h : ∃ N : ℕ, ∀ R ≥ N, ∀ x ∈ box d R, |u x| ≤ exp (a*R)) : X a u := by
  obtain ⟨N,h⟩ := h
  refine ⟨exp (a*N),exp_pos _,fun R x hx => ?_⟩
  rw [← exp_add,← mul_add,← Nat.cast_add]
  exact h (N+R) (by omega) x (box_mono (by omega) hx)

theorem of_zero (h : ZeroType u) (ha : 0 < a) : X a u := by
  apply X.of_eventual ha
  simpa only [Real.norm_eq_abs] using h a ha

theorem zero_of_X (h : ∀ a > (0:ℝ), X a u) : ZeroType u := by
  intro ε hε
  obtain ⟨C,_,hC⟩ := h (ε/2) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (C/(ε/2))
  refine ⟨N,fun R hR x hx => ?_⟩
  have h₁ : C < (R:ℝ)*(ε/2) :=
    (div_lt_iff₀ (by positivity : 0 < ε/2)).mp (hN.trans_le (Nat.cast_le.mpr hR))
  have h₂ : C ≤ exp (ε/2*R) := by linarith [Real.add_one_le_exp (ε/2*R)]
  rw [Real.norm_eq_abs]
  refine (hC R x hx).trans ((mul_le_mul_of_nonneg_right h₂ (exp_pos _).le).trans ?_)
  rw [← exp_add,exp_le_exp]
  linarith

structure Generator (d : ℕ) where
  steps : Finset (Point d)
  pos : steps.Nonempty
  unit : ∀ z ∈ steps, Walk 1 z

namespace Generator
variable (G : Generator d)

theorem card_pos : (0:ℝ) < G.steps.card := by exact_mod_cast Finset.card_pos.mpr G.pos

def avg : Module.End ℝ (Point d → ℝ) where
  toFun u x := (∑ z ∈ G.steps, u (x+z)) / G.steps.card
  map_add' u v := by ext x; simp [sum_add_distrib,add_div]
  map_smul' c u := by ext x; simp [← mul_sum,mul_div_assoc]

def err : Module.End ℝ (Point d → ℝ) := LinearMap.id - G.avg

theorem avg_apply (u : Point d → ℝ) (x : Point d) :
    G.avg u x = (∑ z ∈ G.steps, u (x+z)) / G.steps.card := rfl

theorem err_apply (u : Point d → ℝ) (x : Point d) :
    G.err u x = u x - G.avg u x := rfl

theorem constant (c : ℝ) : G.avg (fun _ => c) = fun _ => c := by
  ext x
  rw [avg_apply,sum_const,nsmul_eq_mul]
  exact mul_div_cancel_left₀ c G.card_pos.ne'

theorem commute (H : Generator d) (u : Point d → ℝ) :
    G.avg (H.avg u) = H.avg (G.avg u) := by
  ext x
  simp only [avg_apply,← Finset.sum_div]
  rw [div_right_comm,Finset.sum_comm]
  simp only [add_right_comm x]

theorem harmonic (hu : Harmonic u) : Harmonic (G.avg u) := by
  intro x
  simp only [avg_apply,smul_eq_mul,← add_div,← Finset.sum_div,← mul_div_assoc,
    ← sum_add_distrib,mul_sum]
  rw [Finset.sum_comm (s := univ)]
  congr 1
  exact sum_congr rfl fun z _ => translate hu z x

theorem large (u : Point d → ℝ) (x : Point d) {M : ℝ}
    (hb : ∀ z ∈ G.steps, |u (x+z)| ≤ M) : |G.avg u x| ≤ M := by
  rw [avg_apply,abs_div,abs_of_pos G.card_pos,div_le_iff₀ G.card_pos]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hb).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem bounded (hu : X a u) : X a (G.avg u) := by
  obtain ⟨C,hC,hu⟩ := hu
  refine ⟨C*exp a,by positivity,fun R x hx => G.large _ _ fun z hz => ?_⟩
  rw [mul_assoc,← exp_add,show a+a*R = a*((R+1:ℕ):ℝ) by push_cast; ring]
  exact hu _ _ (add_box hx (G.unit z hz).in_box)

theorem zeroType (hu : ZeroType u) : ZeroType (G.avg u) :=
  zero_of_X fun _ ha => G.bounded (of_zero hu ha)

theorem pointwise (hu : Harmonic u) (ha : a ≤ cutoff d) {C : ℝ} (hC : 0 < C)
    (hb : ∀ R : ℕ, ∀ x ∈ box d R, |u x| ≤ C * exp (a*R)) :
    ∀ R : ℕ, ∀ x ∈ box d R, |G.err u x| ≤ (C/2) * exp (a*R) := by
  intro R x hx
  by_cases hd : 0 < d
  case neg =>
    have he : ∀ z : Point d, z = 0 := by
      intro z
      funext i
      exact False.elim (by have := i.isLt; omega)
    have hh : G.avg u = u := by
      have huh : u = fun _ => u 0 := funext fun y => congrArg u (he y)
      exact (congrArg G.avg huh).trans ((G.constant _).trans huh.symm)
    rw [err_apply,hh,sub_self,abs_zero]
    positivity
  rw [err_apply,show u x - G.avg u x = G.avg ((fun _ => u x)-u) x by
    rw [map_sub,G.constant]; rfl]
  apply G.large
  intro z hz
  let M := C*exp (a*R)
  have hm : 0 < M := by unfold M; positivity
  have hq : exp (a*((32*d:ℕ):ℝ)) ≤ 2 := by
    rw [← Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)]
    push_cast
    exact (le_div_iff₀ (by positivity : (0:ℝ)<32*d)).mp ha
  have hl : ∀ y ∈ box d (32*d), |u (x+y)| ≤ M*2 := by
    intro y hy
    refine (hb _ _ (add_box hx hy)).trans ?_
    rw [Nat.cast_add,mul_add,Real.exp_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hq hm.le
  have hg := gradient hd hu z (G.unit z hz) _ x hl
  push_cast at hg
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hs : (u (x+z)-u x)^2 ≤ (M/2)^2 := by
    apply (mul_le_mul_iff_right₀ hd').mp
    linarith only [hg, mul_nonneg hd'.le (sq_nonneg (u x))]
  change |u x - u (x+z)| ≤ _
  rw [abs_sub_comm,show C/2 * exp (a*R) = M/2 by unfold M; ring]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs])

end Generator
end CriticalLattice.Filtering
