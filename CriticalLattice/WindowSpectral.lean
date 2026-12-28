import CriticalLattice.WindowFrame
import CriticalLattice.Gaussian

/-!
# Reduction to local Gaussian estimates at one regular scale

The scale may be required to be arbitrarily large, with logarithmically
negligible boundary losses and arbitrarily small height/radius. All
constants are uniform in that scale. The assumptions do not refer to an
integrated window, the size of the negative set, or a subsequence.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace CriticalLattice.Filtering.Window
variable {d : ℕ} {v : Point d → ℝ} {n h L r R : ℕ}


open MeasureTheory
variable {u : Point d → ℝ} {γ D : ℝ}

/-- Scale selection with explicit smallness requirements. -/
structure RegularScale (u : Point d → ℝ) (γ D : ℝ) (r : ℕ) : Prop where
  radius : 0 < r
  positive : 0 < height u r
  jump : height u r ≤ (1-γ)*height u (2*r)
  bounded : height u (4*r) ≤ 4*height u (2*r)
  small : D * height u (2*r) ≤ (2*r:ℕ)
  logs : D * log (4*((2*r:ℕ):ℝ)+1) ≤ height u (2*r)

theorem regular_scale (hd : 3 ≤ d) (hu : Harmonic u) (hz : ZeroType u)
    (hc : SmallLowerSet u 0) (hn : ∃ x, u x < 0) (hf : ∃ x, u x ≠ u 0) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ D : ℝ, 0 < D → ∀ N : ℕ, ∃ r ≥ N, RegularScale u γ D r := by
  obtain ⟨γ,hg,hg',hr⟩ := regular hd hu hz hc hn hf
  refine ⟨γ,hg,hg',fun D hD N => ?_⟩
  obtain ⟨M,hM⟩ := height_small hz D⁻¹ (by positivity)
  obtain ⟨L,hL⟩ := log_absorb hd hu hc hn hf D hD
  obtain ⟨r,hr,hp,hj,hb⟩ := hr (N+M+L+1)
  refine ⟨r,by omega,by omega,hp,hj,hb,?_,hL _ (by omega)⟩
  exact (le_inv_mul_iff₀ hD).mp (hM _ (by omega))

def SpectralInput (d : ℕ) : Prop :=
  ∀ u : Point d → ℝ, Harmonic u → ZeroType u → SmallLowerSet u 0 →
    (∃ x, u x < 0) → (∃ x, u x ≠ u 0) → ∀ γ : ℝ, 0 < γ → γ < 1 →
    ∃ c A q D : ℝ, 0 < c ∧ 0 < A ∧ 0 < q ∧ q < 1 ∧ 0 < D ∧
    ∃ N : ℕ, ∀ r ≥ N, RegularScale u γ D r →
      ∃ G : Set (Fin d → ℝ), MeasurableSet G ∧ IsFiniteMeasure (volume.restrict G) ∧
        c * ((2*r:ℕ):ℝ)^d ≤ (volume.restrict G).real Set.univ ∧
        (volume.restrict G).real Set.univ ≤ A * ((2*r:ℕ):ℝ)^d ∧
        Nonempty (Frame (volume.restrict G) G (negatives u (2*r)) c A q
          (height u (2*r) ^ (d-K d)) (d-2))

theorem estimates_of_spectral (hd : 3 ≤ d) (hs : SpectralInput d) : WindowEstimates d := by
  intro u hu hz hl hn hv
  obtain ⟨γ,hg,hg',hr⟩ := regular_scale hd hu hz hl hn hv
  obtain ⟨c,A,q,D,hc,hA,hq,hq',hD,N,hp⟩ := hs u hu hz hl hn hv γ hg hg'
  have hsum := series_nonneg (d-2) hq
  refine ⟨c^2, 4*A^3*(1 + series (d-2) q), by positivity, by positivity, fun L => ?_⟩
  obtain ⟨r,hr,hreg⟩ := hr D hD (L+N)
  obtain ⟨G,hG,hμ,hm,hv,⟨F⟩⟩ := hp r (by omega) hreg
  letI : IsFiniteMeasure (volume.restrict G) := hμ
  refine ⟨2*r,by omega,fun H hH hH' => ⟨G,F.retained,F.integ,?_,?_⟩⟩
  · refine le_trans ?_ (F.total (ae_restrict_mem hG))
    convert mul_le_mul_of_nonneg_right hm hc.le using 1
    ring
  · have hb := pow_le_pow_left₀ (height_nonneg _ _) (height_bound hH.le hH') (d-K d)
    have hw := pow_nonneg (height_nonneg u (2*r)) (d-K d)
    refine (F.square (ae_restrict_mem hG) hA hq hq' hw).trans ?_
    refine (mul_le_mul hv (mul_le_mul
      (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4*A^2))
      (le_add_of_nonneg_left zero_le_one) hsum (by positivity)) (by positivity)
      (by positivity)).trans_eq ?_
    ring

theorem of_spectral (hd : 3 ≤ d) (hs : SpectralInput d) : WindowCount d :=
  windows_of_estimates (estimates_of_spectral hd hs)

theorem gaussian_of_spectral (hd : 3 ≤ d) (hs : SpectralInput d) : Gaussian d :=
  gaussian_of_windows hd (of_spectral hd hs)

end CriticalLattice.Filtering.Window
