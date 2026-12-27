import CriticalLattice.Gaussian
import CriticalLattice.Little

/-! A formulation of the remaining separation and power statements on
finite cubes. Scalar extensions beyond the cube are unrestricted. -/
noncomputable section
open Finset Real
open scoped Classical
namespace CriticalLattice.Filtering
variable {d : ℕ}

def InteriorHarmonic (v : Point d → ℝ) (N : ℕ) :=
  ∀ x ∈ box d (N-1), 2*d*v x = nbr v x

def PackingEstimate (d : ℕ) : Prop :=
  ∃ (B : ℕ) (C : ℝ), 0 < B ∧ 0 < C ∧
  ∀ (v : Point d → ℝ) (N h : ℕ), InteriorHarmonic v N → v 0 ≠ 0 → 1 ≤ h → h ≤ N →
    ∃ S : Finset (Point d), S ⊆ box d N ∧ N ^ K d ≤ B * h^K d * S.card ∧
      (∀ z ∈ S, exp (-C*N) * |v 0| < |v z|) ∧
      ∀ z ∈ S, ∀ w ∈ S, z ≠ w → z-w ∉ box d (h-1)

def PowerEstimate (d : ℕ) : Prop :=
  ∀ A : ℕ, ∃ M R₀ : ℕ, 0 < M ∧ ∀ R ≥ R₀, ∀ P, Power (bank d) M P →
    ∀ u : Point d → ℝ, InteriorHarmonic u (30*R) →
      (Exc (30*R) u 0).card ≤ A * R^K d → ∀ z ∈ box d (10*R), applyWord P u z = 0

theorem power_input (hp : PowerEstimate d) : UniformPower (bank d) := by
  intro A
  obtain ⟨M,L,hm,h⟩ := hp (A*30^K d)
  let R := L+1
  refine ⟨M,30*R,hm,by unfold R; positivity,fun P hP u hu he => ?_⟩
  exact h R (by unfold R;omega) P hP u (fun x _ => hu x)
    (by rwa [mul_pow,← mul_assoc] at he) 0 (by simp)

theorem packing_input (hs : PackingEstimate d) : Separated d := by
  obtain ⟨B,C,hB,hC,h⟩ := hs
  refine ⟨B*3^K d,C,by positivity,hC,fun v hv x hx N m hm hN => ?_⟩
  let u := fun z => v (z+x)
  obtain ⟨S,hS,hc,hv',hsep⟩ := h u N (3*m) (fun z _ => translate hv x z)
    (by simpa [u] using hx) (by omega) hN
  refine ⟨S.image (fun z => z+x),?_,?_,?_⟩
  · intro z hz w hw hne
    obtain ⟨z,hzS,rfl⟩ := mem_image.mp hz
    obtain ⟨w,hwS,rfl⟩ := mem_image.mp hw
    apply disjoint_left.mpr
    intro a ha ha'
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨c,hc,he⟩ := mem_image.mp ha'
    apply hsep z hzS w hwS (by intro heq; exact hne (congrArg (fun t => t+x) heq))
    rw [mem_box]
    intro i
    have hh := congrFun he i
    simp only [Pi.add_apply] at hh
    have hb' := mem_box.mp hb i
    have hc' := mem_box.mp hc i
    rw [Pi.sub_apply]
    omega
  · rw [card_image_of_injective _ (fun _ _ h => add_right_cancel h)]
    rwa [mul_pow,← mul_assoc] at hc
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact ⟨by simpa using hS hw,by simpa [u] using hv' w hw⟩

/-- All five premises here concern internal steps in the manuscript.
The hypothesis of this theorem is kept separate from external references. -/
structure Inputs (d : ℕ) : Prop where
  packing : PackingEstimate d
  power : PowerEstimate d
  amplification : AmplificationInput d
  tails : LowerTails d
  windows : WindowCount d

theorem Inputs.forward (h : Inputs d) (hd : 3 ≤ d) :
    RealFixedForward d ∧ RealMovingForward d :=
  forward_even hd (packing_input h.packing) (power_input h.power)
    h.amplification h.tails h.windows

theorem reduction (hd : 3 ≤ d) (h : Inputs (EvenReduction d)) :
    RealFixedForward d ∧ RealMovingForward d := by
  have h' := h.forward (by have := even_reduction_ge hd; omega)
  exact ⟨fixed_reduce hd h'.1,moving_reduce hd h'.2⟩

theorem critical_real (hd : 3 ≤ d) (h : Inputs (EvenReduction d))
    {u : Point d → ℝ} (hu : Harmonic u) (b : ℝ) :
    (SmallLowerSet u b ↔ ∃! c, b ≤ c ∧ Fixed u c) ∧
    (SmallExponentialLower u ↔ ∃! w, Background u w) := by
  have h' := h.forward (by have := even_reduction_ge hd; omega)
  exact ⟨fixed_real hd h'.1 hu b,moving_real hd h'.2 hu⟩

theorem critical_complex (hd : 3 ≤ d) (h : Inputs (EvenReduction d))
    {u : Point d → ℂ} (hu : Harmonic u) (B : ℝ) :
    (SmallUpperNorm u B ↔ ∃! c, ‖c‖ ≤ B ∧ Fixed u c) ∧
    (SmallExponentialNorm u ↔ ∃! w, Background u w) := by
  have h' := h.forward (by have := even_reduction_ge hd; omega)
  exact ⟨fixed_complex hd h'.1 hu B,moving_complex hd h'.2 hu⟩

end CriticalLattice.Filtering
