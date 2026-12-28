import CriticalLattice.MixCover

/-! The fixed and moving forward implications use only the support of
the residual. This route avoids assuming uniform local amplification
for products with several directions. -/
noncomputable section
namespace CriticalLattice.Filtering.Layer
variable {d : ℕ} {u : Point d → ℝ}

structure Core (d : ℕ) : Prop where
  separation : Separated d
  power : UniformPower (bank d)
  mixed : MixedStep d

theorem Core.decompose (h : Core d) (hd : 3 ≤ d) (hu : Harmonic u)
    (hc : SmallExponentialNorm u) : ∃ w, Background u w := by
  obtain ⟨n,w,_,hw,hz,hk⟩ := background (by omega) (bank_nonempty hd) hu
    (small_type h.separation h.power hu hc)
  exact ⟨w,hw,hz,hu.sub hw,residual hd h.separation h.mixed (hu.sub hw) (hc.sub hz) hk⟩

theorem Core.constant (h : Core d) (hd : 3 ≤ d) (hg : Gaussian d) (hu : Harmonic u)
    (hc : SmallExponentialNorm u) {b : ℝ} (hb : SmallLowerSet u b) :
    ∃ c, Fixed u c := by
  obtain ⟨n,c,_,hk⟩ := fixed_background (by omega) (bank_nonempty hd) hu
    (small_type h.separation h.power hu hc) hg hb
  have hv := hu.sub (harmonic_const c)
  exact ⟨c,hv,residual hd h.separation h.mixed hv (hc.sub (zeroType_const c)) hk⟩

theorem Core.forward (h : Core d) (hd : 3 ≤ d) (ht : LowerTails d) (hg : Gaussian d) :
    RealFixedForward d ∧ RealMovingForward d := by
  constructor
  · intro u b hu hb
    obtain ⟨c,hc⟩ := h.constant hd hg hu (ht u hu (fixed_level_to_lower hb)) hb
    exact ⟨c,(fixed_lower_criterion hd hc b).mp hb,hc⟩
  · intro u hu hb
    exact h.decompose hd hu (ht u hu hb)

end CriticalLattice.Filtering.Layer
