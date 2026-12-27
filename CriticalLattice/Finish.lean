import CriticalLattice.Heavy
import CriticalLattice.Complex

/-! Local heavy-plane estimates and the final implications for thresholds. -/
noncomputable section
namespace CriticalLattice
open Finset
open scoped Classical
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- A single fixed exponential rate works for the whole function. Each
point may have its own starting radius and its own choice of planes. -/
def Amplified (v : Point d → E) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ A B : ℕ, ∀ x, v x ≠ 0 → HeavyAt (largeSites v η) A B x

theorem Amplified.supported {v : Point d → E} (h : Amplified v)
    (hc : SmallExponentialNorm v) : PlaneSupported v := by
  obtain ⟨η,hη,A,B,hh⟩ := h
  exact supported_of_heavy hc hη A B hh

theorem half_threshold {u w : Point d → E} (hz : ZeroType w)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ R ≥ N, ∀ x ∈ box d R,
      Real.exp (ε*R) < ‖(u-w) x‖ → Real.exp (ε/2*R) < ‖u x‖ := by
  obtain ⟨B,hB⟩ := hz (ε/2) (by positivity)
  obtain ⟨C,hC⟩ := exists_nat_gt (1/(ε/2))
  refine ⟨B+C, fun R hR x hx hp => ?_⟩
  let t := ε/2 * R
  have h₁ : 1 < (R:ℝ)*(ε/2) :=
    (div_lt_iff₀ (by positivity : 0 < ε/2)).mp (hC.trans_le (Nat.cast_le.mpr (by omega)))
  have h₂ : 2 ≤ Real.exp t := by
    unfold t
    linarith [Real.add_one_le_exp (ε/2*R)]
  by_contra! he
  apply hp.not_ge
  calc
    ‖(u-w) x‖ ≤ ‖u x‖ + ‖w x‖ := norm_sub_le _ _
    _ ≤ Real.exp t + Real.exp t := add_le_add he (hB R (by omega) x hx)
    _ ≤ Real.exp t * Real.exp t := by
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_right h₂ (Real.exp_pos t).le
    _ = Real.exp (ε*R) := by rw [← Real.exp_add]; congr 1; unfold t; ring

theorem SmallExponentialNorm.sub {u w : Point d → E} (h : SmallExponentialNorm u)
    (hz : ZeroType w) : SmallExponentialNorm (u-w) := by
  intro ε hε
  obtain ⟨C,N,hN⟩ := h (ε/2) (by positivity)
  obtain ⟨M,hM⟩ := half_threshold (u:=u) hz ε hε
  refine ⟨C,M+N,fun R hR => le_trans (card_le_card ?_) (hN R (by omega))⟩
  intro x hx
  obtain ⟨hb,ht⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hb,hM R (by omega) x hb ht⟩

def LittleTails (u : Point d → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ N : ℕ, ∀ R ≥ N,
    A * (largeSites u ε R).card < R^K d

theorem LittleTails.rigid {u w : Point d → E} (h : LittleTails u)
    (hz : ZeroType w) (ha : Amplified (u-w)) : u = w := by
  obtain ⟨η,hη,A,B,hh⟩ := ha
  obtain ⟨N,hN⟩ := h (η/2) (by positivity) A
  obtain ⟨M,hM⟩ := half_threshold (u:=u) hz η hη
  funext x
  by_contra hx
  obtain ⟨L,hL⟩ := hh x (sub_ne_zero.mpr hx)
  let R := N+M+L
  obtain ⟨P,_,hP⟩ := hL R (by unfold R;omega)
  have hsub : (largeSites (u-w) η R).filter P.Holds ⊆ largeSites u (η/2) R := by
    intro y hy
    obtain ⟨hb,ht⟩ := mem_filter.mp (mem_filter.mp hy).1
    exact mem_filter.mpr ⟨hb,hM R (by unfold R;omega) y hb ht⟩
  exact (hN R (by unfold R;omega)).not_ge (hP.trans (Nat.mul_le_mul_left _ (card_le_card hsub)))

variable [NormedSpace ℝ E]

theorem background_of_amplification {u w : Point d → E}
    (hu : Harmonic u) (hc : SmallExponentialNorm u) (hw : Harmonic w)
    (hz : ZeroType w) (ha : Amplified (u-w)) : Background u w :=
  ⟨hw,hz,hu.sub hw,ha.supported (hc.sub hz)⟩

def LowerTails (d : ℕ) : Prop :=
  ∀ u : Point d → ℝ, Harmonic u → SmallExponentialLower u → SmallExponentialNorm u

def FixedLocal (d : ℕ) : Prop :=
  ∀ (u : Point d → ℝ) (b : ℝ), Harmonic u → SmallLowerSet u b →
    ∃ c : ℝ, Amplified (u - fun _ => c)

def MovingLocal (d : ℕ) : Prop :=
  ∀ u : Point d → ℝ, Harmonic u → SmallExponentialNorm u →
    ∃ w, Harmonic w ∧ ZeroType w ∧ Amplified (u-w)

theorem fixed_from_local (hd : 3 ≤ d) (ht : LowerTails d) (hl : FixedLocal d) :
    RealFixedForward d := by
  intro u b hu hb
  obtain ⟨c,ha⟩ := hl u b hu hb
  have he : SmallExponentialLower u := by
    intro ε hε
    obtain ⟨C,N,hN⟩ := hb
    obtain ⟨M,hM⟩ := zeroType_const (d:=d) b ε hε
    refine ⟨C,N+M,fun R hR => le_trans (card_le_card ?_) (hN R (by omega))⟩
    intro x hx
    obtain ⟨hbox,hx⟩ := mem_filter.mp hx
    have h₀ := hM R (by omega) x hbox
    rw [Real.norm_eq_abs,abs_le] at h₀
    exact mem_filter.mpr ⟨hbox,hx.trans_le h₀.1⟩
  have hf : Fixed u c :=
    (background_of_amplification hu (ht u hu he) (harmonic_const c) (zeroType_const c) ha).2.2
  exact ⟨c,(fixed_lower_criterion hd hf b).mp hb,hf⟩

theorem moving_from_local (ht : LowerTails d) (hl : MovingLocal d) : RealMovingForward d := by
  intro u hu hb
  have hc := ht u hu hb
  obtain ⟨w,hw,hz,ha⟩ := hl u hu hc
  exact ⟨w,background_of_amplification hu hc hw hz ha⟩

end CriticalLattice
