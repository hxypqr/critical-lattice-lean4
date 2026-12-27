import CriticalLattice.Mode

noncomputable section
namespace CriticalLattice.Amplification

open Finset
open scoped Classical
variable {d r C : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def rate (C : ℕ) := Real.log 2 / (24*C)

theorem rate_pos (hc : 0 < C) : 0 < rate C :=
  div_pos (Real.log_pos (by norm_num)) (by positivity)

theorem power_to_exp (hc : 0 < C) {v : ℝ} (hv : 0 < v) :
    ∃ N : ℕ, ∀ R ≥ N, ∀ n : ℕ, R ≤ 12*C*n →
      Real.exp (rate C * R) < (2:ℝ)^n * v := by
  have hη := rate_pos hc
  obtain ⟨N,hN⟩ := exists_nat_gt ((1/v)/rate C)
  refine ⟨N,fun R hR n hn => ?_⟩
  have he : 1/v < (R:ℝ) * rate C :=
    (div_lt_iff₀ hη).mp (hN.trans_le (Nat.cast_le.mpr hR))
  have h₁ : 1 < Real.exp (rate C*R) * v :=
    (div_lt_iff₀ hv).mp (by linarith [Real.add_one_le_exp (rate C*R)])
  have h₂ : rate C*R + rate C*R ≤ (n:ℝ)*Real.log 2 := by
    have h₃ : (R:ℝ) ≤ 12*C*n := by exact_mod_cast hn
    calc
      _ ≤ rate C*(12*C*n) + rate C*(12*C*n) := add_le_add
        (mul_le_mul_of_nonneg_left h₃ hη.le) (mul_le_mul_of_nonneg_left h₃ hη.le)
      _ = _ := by unfold rate; field_simp;ring
  calc
    _ < Real.exp (rate C*R) * (Real.exp (rate C*R) * v) :=
      lt_mul_of_one_lt_right (Real.exp_pos _) h₁
    _ ≤ _ := by
      rw [← mul_assoc,← Real.exp_add]
      have h₄ := Real.exp_le_exp.mpr h₂
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)] at h₄
      exact mul_le_mul_of_nonneg_right h₄ hv.le

variable {F : Frame d r} {u : Point d → E}

lemma radius_sandwich (hc : 0 < C) (R : ℕ) (hr : 6*C ≤ R) :
    let n := R / (6*C)
    6*C*n ≤ R ∧ R ≤ 12*C*n := by
  intro n
  have hdiv : 6*C*n ≤ R := Nat.mul_div_le R _
  have hn : 1 ≤ n := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hr)
  have hlt : R < (n+1)*(6*C) :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0 < 6*C)).mp (Nat.lt_succ_self _)
  constructor
  · exact hdiv
  nlinarith

/-- Global amplification from a one-axis mode, with constants uniform over
the nonzero sites. This is the first-order one-direction case. -/
theorem Mode.amplified (hd : 3 ≤ d) (h : Mode F u) : Amplified u := by
  obtain ⟨C,hc,hC⟩ := grid_bound F.a F.L
  refine ⟨rate C,rate_pos hc,(12*C)^K d,0,fun x hx => ?_⟩
  obtain ⟨N,hN⟩ := power_to_exp hc (norm_pos_iff.mpr hx)
  obtain ⟨S,hx'⟩ := box_exhaust x
  refine ⟨N+6*C+2*S,fun R hR => ?_⟩
  let n := R / (6*C)
  obtain ⟨hn,hn'⟩ := radius_sandwich hc R (by omega)
  change 6*C*n ≤ R at hn
  change R ≤ 12*C*n at hn'
  obtain ⟨σ,hσ,hv⟩ := h.local_boost hd x n
  let B := Icc (-(n:ℤ)) (n:ℤ) ×ˢ box r n
  have hsub : B.image (embed F x σ n) ⊆ (largeSites u (rate C) R).filter (F.atPoint x).Holds := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    have hg := (hN R (by omega) n hn').trans_le (hv p hp)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,hg⟩,F.Holds_grid _ _⟩
    have h₁ := mem_Icc.mp (mem_product.mp hp).1
    have h₂ := (mem_product.mp hp).2
    have h₃ : -(↑(3*n:ℕ) : ℤ) ≤ σ*(2*n+p.1) ∧ σ*(2*n+p.1) ≤ (↑(3*n:ℕ) : ℤ) := by
      rcases hσ with rfl|rfl <;> push_cast <;> omega
    have h₄ := hC (3*n) _ h₃.1 h₃.2 p.2 (box_mono (by omega) h₂)
    exact box_mono (show S+C*(3*n) ≤ R by nlinarith) (add_box hx' h₄)
  have hcard : (B.image (embed F x σ n)).card = (2*n+1)^K d := by
    have hi : (Icc (-(n:ℤ)) (n:ℤ)).card = 2*n+1 := by rw [Int.card_Icc];omega
    rw [card_image_of_injective _ (embed_inj _ _ (by omega) _)]
    unfold B
    rw [card_product,hi,card_box,← F.full,pow_succ']
  refine ⟨F.atPoint x,?_,?_⟩
  · refine ⟨0,by simp,?_⟩
    have heq : (F.atPoint x).offset 0 = F.atPoint x := by simp [Plane.offset]
    rw [heq]
    exact F.Holds_self x
  calc
    R^K d ≤ (12*C*n)^K d := Nat.pow_le_pow_left hn' _
    _ ≤ (12*C)^K d * (2*n+1)^K d := by rw [mul_pow];gcongr;omega
    _ ≤ _ := Nat.mul_le_mul_left _ (hcard ▸ card_le_card hsub)

theorem Mode.cover (hd : 3 ≤ d) (h : Mode F u) (ht : SmallExponentialNorm u) :
    PlaneSupported u := (h.amplified hd).supported ht

end CriticalLattice.Amplification
