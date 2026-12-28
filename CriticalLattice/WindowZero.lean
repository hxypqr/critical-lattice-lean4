import CriticalLattice.WindowRegular

/-!
# One-sided rigidity along slowly growing subsequences

The sparse negative-set growth estimate has no frequency or Fourier inputs.
We use a lower limit rather than a uniform bound on the entire sequence of
radii. This applies, in particular, to polynomially bounded functions.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace CriticalLattice.Filtering.Window
variable {d : ℕ} {v : Point d → ℝ} {n h L r R : ℕ}


variable {u : Point d → ℝ}

theorem height_sub (u : Point d → ℝ) (b : ℝ) (R : ℕ) :
    height (u - fun _ => b) R ≤ height u R + log (1+|b|) := by
  have hs := size_one u R
  have hl : size (u - fun _ => b) R ≤ size u R * (1+|b|) := by
    apply size_le (one_le_mul_of_one_le_of_one_le hs (le_add_of_nonneg_right (abs_nonneg _)))
    intro x hx
    refine (abs_sub _ _).trans ?_
    rw [mul_add,mul_one]
    exact add_le_add (le_size hx) (le_mul_of_one_le_left (abs_nonneg _) hs)
  unfold height
  rw [← log_mul (zero_lt_one.trans_le hs).ne' (by positivity)]
  exact log_le_log (zero_lt_one.trans_le (size_one _ _)) hl

theorem shift_data {b : ℝ} (hu : Harmonic u) (hc : SmallLowerSet u b)
    (hf : u ≠ fun _ => u 0) :
    let w := u - fun _ => b
    Harmonic w ∧ SmallLowerSet w 0 ∧ (∃ x, w x < 0) ∧ (∃ x, w x ≠ w 0) := by
  refine ⟨hu.sub (harmonic_const b),?_,?_,?_⟩
  · simpa only [SmallLowerSet,Pi.sub_apply,sub_neg] using hc
  · by_contra! h
    exact hf (Liouville.bounded_below_constant hu (b:=b) fun x => sub_nonneg.mp (h x))
  · by_contra! h
    exact hf (funext fun x => sub_left_inj.mp (show u x - b = u 0 - b from h x))

/-- A nonconstant harmonic function with a critical lower-level count grows
at least at the stated stretched exponential rate. -/
theorem critical_growth (hd : 3 ≤ d) (hu : Harmonic u) {b : ℝ} (hc : SmallLowerSet u b)
    (hf : u ≠ fun _ => u 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ R ≥ N,
      (R:ℝ)^(d-K d) ≤ C * (1+height u R)^(d-1) := by
  obtain ⟨hw,hc',hn,hf'⟩ := shift_data hu hc hf
  obtain ⟨C,hC,N,h⟩ := power_growth hd hw hc' hn hf'
  let D := log (1+|b|)
  have hD : 0 ≤ D := log_nonneg (le_add_of_nonneg_right (abs_nonneg _))
  refine ⟨C*(1+D)^(d-1),by positivity,N,fun R hR => ?_⟩
  rw [mul_assoc,← mul_pow]
  refine (h R hR).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (height_nonneg _ _) ((height_sub u b R).trans ?_) _) hC.le)
  change height u R + D ≤ _
  linarith only [mul_nonneg hD (height_nonneg u R)]

theorem slow_liouville (hd : 3 ≤ d) (hu : Harmonic u) {b : ℝ} (hc : SmallLowerSet u b)
    (hs : ∀ C : ℝ, 0 < C → ∀ N : ℕ, ∃ R ≥ N,
      C * (1 + height u R)^(d-1) < (R:ℝ)^(d-K d)) :
    u = fun _ => u 0 := by
  by_contra hf
  obtain ⟨C,hC,N,h⟩ := critical_growth hd hu hc hf
  obtain ⟨R,hR,h'⟩ := hs C hC N
  exact h'.not_ge (h R hR)

end CriticalLattice.Filtering.Window
