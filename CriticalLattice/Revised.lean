import CriticalLattice.Route
import CriticalLattice.TailApprox
import CriticalLattice.WindowConcentration

/-! Remaining hypotheses on the revised proof path, in the even dimension only. -/
noncomputable section
namespace CriticalLattice.Filtering.Layer
variable {d : ℕ}

structure Remaining (d : ℕ) : Prop extends Core d where
  approximation : Tails.Approximation d
  remez : External.DiscreteRemez d
  localWindows : Window.LocalInput d

theorem Remaining.forward (h : Remaining d) (hd : 3 ≤ d) :
    RealFixedForward d ∧ RealMovingForward d :=
  h.toCore.forward hd (Tails.lower_of_approximation hd h.approximation h.remez)
    (Window.gaussian_of_local hd h.localWindows)

theorem critical_real (hd : 3 ≤ d) (h : Remaining (EvenReduction d))
    {u : Point d → ℝ} (hu : Harmonic u) (b : ℝ) :
    (SmallLowerSet u b ↔ ∃! c, b ≤ c ∧ Fixed u c) ∧
    (SmallExponentialLower u ↔ ∃! w, Background u w) := by
  have h' := h.forward (by have := even_reduction_ge hd; omega)
  exact ⟨fixed_real hd h'.1 hu b,moving_real hd h'.2 hu⟩

theorem critical_complex (hd : 3 ≤ d) (h : Remaining (EvenReduction d))
    {u : Point d → ℂ} (hu : Harmonic u) (B : ℝ) :
    (SmallUpperNorm u B ↔ ∃! c, ‖c‖ ≤ B ∧ Fixed u c) ∧
    (SmallExponentialNorm u ↔ ∃! w, Background u w) := by
  have h' := h.forward (by have := even_reduction_ge hd; omega)
  exact ⟨fixed_complex hd h'.1 hu B,moving_complex hd h'.2 hu⟩

end CriticalLattice.Filtering.Layer
