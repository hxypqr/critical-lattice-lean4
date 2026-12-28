import CriticalLattice.WindowSpectral
import CriticalLattice.WindowShell

/-!
# Concentration on a separated shell for an entire cube of Gaussian centers

With R = 2r, the inverse squared length used below is 64 H(R) / R².
The entire argument applies to arbitrary real lattice functions satisfying
the height inequalities. The second theorem chooses the regular radius
from harmonicity, zero exponential type and the one-sided count.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace CriticalLattice.Filtering.Window
variable {d : ℕ} {v : Point d → ℝ} {n h L r R : ℕ}


open MeasureTheory
variable {u : Point d → ℝ} {γ D : ℝ} {J : ℕ}

/-- Spatial localization, uniform over a cube of radius r/J. -/
structure Concentration (u : Point d → ℝ) (γ : ℝ) (r J : ℕ) : Prop where
  localized : ∃ (t : ℝ) (b : Fin d → ℝ), (r:ℝ) ≤ t ∧ t + r/(J:ℝ) ≤ 2*r ∧
    ∀ a : Fin d → ℝ, (∀ i, |a i - b i| ≤ r/(J:ℝ)) →
      (∀ i, |a i| ≤ t-r/(J:ℝ)) ∧ 0 < totalWeight u r a ∧
      (∑ x ∈ outside d r t, weight u r a x / totalWeight u r a) ≤
        exp (-(γ * height u (2*r) / J / 2))

theorem concentration (hr : RegularScale u γ D r) (hJ : 2 ≤ J)
    (hB : 256*(d:ℝ) ≤ γ*J)
    (hE : d * log (4*((2*r:ℕ):ℝ)+1) ≤ γ * height u (2*r) / J / 2) :
    Concentration u γ r J := by
  have hj : 0 < J := by omega
  have hpos := hr.radius
  obtain ⟨t,ht,ht',hgap,hp⟩ := shell_gain hj hpos hr.positive hr.jump
  obtain ⟨x,hx,he⟩ := max_site hp
  have hs : 2 * (r/(J:ℝ)) ≤ t := by
    rw [← mul_div_assoc]
    exact le_trans ((div_le_iff₀ (by positivity : (0:ℝ) < J)).mpr
      (show 2*(r:ℝ) ≤ (r:ℝ)*J from by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hJ) (by positivity))) ht
  have hx' : x ∈ box d (4*r) := by
    refine box_mono ?_ hx
    have h := Nat.floor_le (show 0 ≤ t + r/(J:ℝ) from add_nonneg
      ((Nat.cast_nonneg _).trans ht) (by positivity))
    have h' : ⌊t + r/(J:ℝ)⌋₊ ≤ 2*r := by exact_mod_cast h.trans ht'
    omega
  obtain ⟨b,hb⟩ := center (by positivity) hs hx
  refine ⟨t,b,ht,ht',fun a ha => ?_⟩
  obtain ⟨hc,hd⟩ := hb a ha
  have hZ := total_lower hx' he (weight_close hpos hj hB hd)
  have hz := (exp_pos _).trans_le hZ
  have hle (i : Fin d) : |a i| ≤ 2*r :=
    (hc i).trans (by linarith [show 0 ≤ r/(J:ℝ) by positivity])
  exact ⟨hc,hz,outside_upper hz hE
    (fun _ hx => outside_weight hpos hle hr.bounded hZ hgap hx)⟩

theorem concentration_eventually (hd : 3 ≤ d) (hu : Harmonic u)
    (hc : SmallLowerSet u 0) (hn : ∃ x, u x < 0) (hf : ∃ x, u x ≠ u 0)
    (hγ : 0 < γ) (hJ : 2 ≤ J) (hB : 256*(d:ℝ) ≤ γ*J) :
    ∃ N : ℕ, ∀ r ≥ N, ∀ D : ℝ, RegularScale u γ D r → Concentration u γ r J := by
  have hd' : 0 < d := by omega
  have hJ' : 0 < J := by omega
  obtain ⟨N,hN⟩ := log_absorb hd hu hc hn hf (2*J*d/γ) (by positivity)
  refine ⟨N,fun r hr D h => concentration h hJ hB ?_⟩
  have hh := hN (2*r) (by omega)
  rw [div_mul_eq_mul_div, div_le_iff₀ hγ] at hh
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2), le_div_iff₀ (by positivity : (0:ℝ)<J)]
  convert hh using 1 <;> ring

theorem regular_concentration (hd : 3 ≤ d) (hu : Harmonic u) (hz : ZeroType u)
    (hc : SmallLowerSet u 0) (hn : ∃ x, u x < 0) (hf : ∃ x, u x ≠ u 0) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∃ J : ℕ, 2 ≤ J ∧ 256*(d:ℝ) ≤ γ*J ∧
      ∀ D : ℝ, 0 < D → ∀ N : ℕ, ∃ r ≥ N, RegularScale u γ D r ∧ Concentration u γ r J := by
  obtain ⟨γ,hγ,hγ',hr⟩ := regular_scale hd hu hz hc hn hf
  obtain ⟨j,hj⟩ := exists_nat_gt (256*d/γ)
  have hB : 256*(d:ℝ) ≤ γ*(↑(j+2:ℕ):ℝ) := by
    rw [mul_comm γ]
    exact (div_le_iff₀ hγ).mp (hj.le.trans (Nat.cast_le.mpr (show j ≤ j+2 by omega)))
  obtain ⟨M,hM⟩ := concentration_eventually (J:=j+2) hd hu hc hn hf hγ (by omega) hB
  refine ⟨γ,hγ,hγ',j+2,by omega,hB,fun D hD N => ?_⟩
  obtain ⟨r,hR,h⟩ := hr D hD (M+N)
  exact ⟨r,by omega,h,hM r (by omega) D h⟩

/-- Remaining local estimates, with the separated shell already supplied. -/
def LocalInput (d : ℕ) : Prop :=
  ∀ u : Point d → ℝ, Harmonic u → ZeroType u → SmallLowerSet u 0 →
    (∃ x, u x < 0) → (∃ x, u x ≠ u 0) → ∀ γ : ℝ, 0 < γ → γ < 1 →
    ∀ J : ℕ, 2 ≤ J → 256*(d:ℝ) ≤ γ*J →
    ∃ c A q D : ℝ, 0 < c ∧ 0 < A ∧ 0 < q ∧ q < 1 ∧ 0 < D ∧
    ∃ N : ℕ, ∀ r ≥ N, RegularScale u γ D r → Concentration u γ r J →
      ∃ G : Set (Fin d → ℝ), MeasurableSet G ∧ IsFiniteMeasure (volume.restrict G) ∧
        c * ((2*r:ℕ):ℝ)^d ≤ (volume.restrict G).real Set.univ ∧
        (volume.restrict G).real Set.univ ≤ A * ((2*r:ℕ):ℝ)^d ∧
        Nonempty (Frame (volume.restrict G) G (negatives u (2*r)) c A q
          (height u (2*r) ^ (d-K d)) (d-2))

theorem spectral_of_local (hd : 3 ≤ d) (hs : LocalInput d) : SpectralInput d := by
  intro u hu hz hc hn hf γ hγ hγ'
  obtain ⟨j,hj⟩ := exists_nat_gt (256*d/γ)
  have hB : 256*(d:ℝ) ≤ γ*(↑(j+2:ℕ):ℝ) := by
    rw [mul_comm γ]
    exact (div_le_iff₀ hγ).mp (hj.le.trans (Nat.cast_le.mpr (show j ≤ j+2 by omega)))
  obtain ⟨M,hM⟩ := concentration_eventually (J:=j+2) hd hu hc hn hf hγ (by omega) hB
  obtain ⟨c,A,q,D,hc,hA,hq,hq',hD,N,hN⟩ := hs u hu hz hc hn hf γ hγ hγ' (j+2) (by omega) hB
  exact ⟨c,A,q,D,hc,hA,hq,hq',hD,N+M,fun r hr h => hN r (by omega) h (hM r (by omega) D h)⟩

theorem of_local (hd : 3 ≤ d) (hs : LocalInput d) : WindowCount d :=
  of_spectral hd (spectral_of_local hd hs)

theorem gaussian_of_local (hd : 3 ≤ d) (hs : LocalInput d) : Gaussian d :=
  gaussian_of_windows hd (of_local hd hs)

end CriticalLattice.Filtering.Window
