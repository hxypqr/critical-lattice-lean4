import CriticalLattice.Absolute

/-! The last summation of Section 9. Integrability of each component
suffices for both exchanges with the finite sum. No joint integral
or product measure is required. -/
noncomputable section
open Finset Real MeasureTheory
open scoped Classical
namespace CriticalLattice.Filtering
variable {d : ℕ}

theorem integrated_overlap {α ι : Type} [MeasurableSpace α] (μ : Measure α)
    (S : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ S, Integrable (f i) μ) :
    (∫ a, ∑ i ∈ S, f i a ∂μ)^2 ≤ (S.card : ℝ) *
      ∫ a, (∫ b, ∑ i ∈ S, f i a * f i b ∂μ) ∂μ := by
  let F := fun i => ∫ a, f i a ∂μ
  have hinner (a : α) :
      (∫ b, ∑ i ∈ S, f i a * f i b ∂μ) = ∑ i ∈ S, f i a * F i := by
    rw [integral_finsetSum S (f:=fun i b => f i a * f i b)
      (fun i hi => (hf i hi).const_mul _)]
    exact sum_congr rfl fun i _ => integral_const_mul _ _
  rw [integral_finsetSum S hf]
  simp_rw [hinner]
  rw [integral_finsetSum S (f:=fun i a => f i a * F i)
    (fun i hi => (hf i hi).mul_const _)]
  have hout (i : ι) : (∫ a, f i a * F i ∂μ) = (F i)^2 := by
    rw [integral_mul_const,pow_two]
  simp_rw [hout]
  simpa [F] using (Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) F)

def negatives (u : Point d → ℝ) (R : ℕ) := (box d (2*R)).filter (fun x => u x < 0)

/-- The mass and overlap estimates for the retained part of the windows.
H can be chosen as the logarithm of the maximum, once positive. -/
def WindowEstimates (d : ℕ) : Prop :=
  ∀ u : Point d → ℝ, Harmonic u → ZeroType u → SmallLowerSet u 0 →
    (∃ x, u x < 0) → (∃ x, u x ≠ u 0) →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, ∃ R ≥ N, ∀ H : ℝ, 0 < H →
      (∀ x ∈ box d R, |u x| ≤ exp H) →
      ∃ (G : Set (Fin d → ℝ)) (f : Point d → (Fin d → ℝ) → ℝ),
        (∀ i ∈ negatives u R, Integrable (f i) (volume.restrict G)) ∧
        c * (R:ℝ)^d ≤ (∫ a in G, ∑ i ∈ negatives u R, f i a) ∧
        (∫ a in G, (∫ b in G, ∑ i ∈ negatives u R, f i a * f i b)) ≤
          C * (R:ℝ)^d * H^(d-K d)

theorem windows_of_estimates (h : WindowEstimates d) : WindowCount d := by
  intro u hu hz hl hn hv
  obtain ⟨c,C,hc,hC,hr⟩ := h u hu hz hl hn hv
  refine ⟨c^2/C,by positivity,fun N => ?_⟩
  obtain ⟨R,hR,hh⟩ := hr (N+1)
  refine ⟨R,by omega,fun H hH hm => ?_⟩
  obtain ⟨G,f,hf,h₁,h₂⟩ := hh H hH hm
  have ht := (pow_le_pow_left₀ (by positivity) h₁ 2).trans
    ((integrated_overlap _ _ f hf).trans (mul_le_mul_of_nonneg_left h₂ (by positivity)))
  have hpos : 0 < (R:ℝ)^d := by
    have : 0 < R := by omega
    positivity
  apply (mul_le_mul_iff_left₀ hpos).mp
  change c^2/C * (R:ℝ)^d * _ ≤ ((negatives u R).card:ℝ) * H^(d-K d) * _
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hC]
  convert ht using 1 <;> ring

end CriticalLattice.Filtering
