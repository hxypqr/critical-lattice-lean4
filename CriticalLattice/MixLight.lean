import CriticalLattice.LayerPower

/-!
# Exceptional levels along one fixed ultrafilter

A fixed ultrafilter tests all translates and all finite products at once.
Changing a translation or the coefficients does not change the set of
exceptional layers. The exceptional levels at a fixed direction are finite.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace CriticalLattice.Filtering
variable {d : ℕ} {u v : Point d → ℝ}

namespace Layer
variable {P : Direction d} {a : Label d} {η : ℝ} {A B : ℕ}
open Filter
variable {n : ℕ} {L : List (Direction d)}

abbrev scalesU : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)

def Light (P : Direction d) (v : Point d → ℝ) (η : ℝ) (A n : ℕ) (a : Label d) :=
  ∀ᶠ R : ℕ in (scalesU : Filter ℕ), A * 3^n *
    ((largeSites v (η / 4^n) (2^n*R)).filter (fun x => level P x = a)).card < R^K d

def Clear (L : List (Direction d)) (u : Point d → ℝ) (η : ℝ) (A n : ℕ) (x : Point d) :=
  ∀ P ∈ L, Light P u η A n (level P x)

def ThinAt (L : List (Direction d)) (u : Point d → ℝ) (η : ℝ) (A n : ℕ) (x : Point d) :=
  ∀ y ∈ box d n, Clear L u η A n (x+y)

theorem alongU {p : ℕ → Prop} (h : ∀ᶠ R in atTop, p R) :
    ∀ᶠ R in (scalesU : Filter ℕ), p R :=
  h.filter_mono (Ultrafilter.of_le _)

theorem light_finite (P : Direction d) (he : 0 < η) (A n : ℕ)
    (hc : SmallExponentialNorm u) :
    {a | ¬ Light P u η A n a}.Finite := by
  obtain ⟨C,N,hN⟩ := hc (η / 4^n) (by positivity)
  let T := A*3^n*(C*(2^n)^K d)
  by_contra hn
  obtain ⟨s,hs,hc'⟩ := Set.Infinite.exists_subset_card_eq hn (T+1)
  have hh : ∀ᶠ R in (scalesU : Filter ℕ), ∀ a ∈ s, R^K d ≤ A * 3^n *
      ((largeSites u (η / 4^n) (2^n*R)).filter (fun x => level P x = a)).card := by
    rw [eventually_all_finset]
    intro a ha
    have hh' : ¬ Light P u η A n a := hs ha
    unfold Light at hh'
    rw [← Ultrafilter.frequently_iff_eventually] at hh'
    simpa only [not_frequently, not_lt] using hh'
  obtain ⟨R,hR,hm⟩ := (hh.and (alongU (eventually_ge_atTop (N+1)))).exists
  let S := largeSites u (η / 4^n) (2^n*R)
  have hsize : S.card ≤ C*(2^n*R)^K d := hN _
    (le_trans (by omega : N ≤ R) (Nat.le_mul_of_pos_left R (by positivity)))
  have hsum : (∑ a ∈ s, (S.filter fun x => level P x = a).card) ≤ S.card := by
    simp only [card_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ _ ∈ S, 1 := sum_le_sum fun x _ => by
        by_cases h : level P x ∈ s <;> simp [h]
      _ = _ := by simp
  have hv := sum_le_sum hR
  rw [sum_const,nsmul_eq_mul,hc',← mul_sum] at hv
  have hw : (T+1) * R^K d ≤ T * R^K d := by
    refine hv.trans ((Nat.mul_le_mul_left _ (hsum.trans hsize)).trans_eq ?_)
    unfold T
    rw [mul_pow]
    ring
  exact Nat.not_succ_le_self _ (Nat.le_of_mul_le_mul_right hw
    (pow_pos (by omega : 0 < R) _))

end Layer

end CriticalLattice.Filtering
