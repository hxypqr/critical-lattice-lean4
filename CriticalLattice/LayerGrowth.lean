import CriticalLattice.Local

/-!
# Exponential growth in the kernel of one positive filter

A single nonzero value forces a doubling within distance 32d. Combining that
fact with separation gives a uniform asymptotic lower count, with the same
rate and coefficient for all solutions and all filters.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace CriticalLattice.Filtering
variable {d : ℕ} {u v : Point d → ℝ}

theorem Generator.double (g : Generator d) (hd : 0 < d) (hu : Harmonic u)
    (hk : g.avg u = 0) (x : Point d) (hx : u x ≠ 0) :
    ∃ y ∈ box d (32*d), 2 * |u x| < |u (x+y)| := by
  by_contra! h
  have hh : |u x| ≤ |u x| / 2 := by
    have e : u x = g.avg ((fun _ => u x)-u) x := by
      rw [map_sub, g.constant, hk, sub_zero]
    conv => lhs; rw [e]
    apply g.large
    intro z hz
    have hg := gradient hd hu z (g.unit z hz) _ x h
    push_cast at hg
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have hs : (u (x+z)-u x)^2 ≤ (|u x|/2)^2 := by
      apply (mul_le_mul_iff_right₀ hd').mp
      linarith only [hg, mul_nonneg hd'.le (sq_nonneg (u x))]
    change |u x - u (x+z)| ≤ _
    rw [abs_sub_comm]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs])
  linarith [abs_pos.mpr hx]

theorem Generator.grow (g : Generator d) (hd : 0 < d) (hu : Harmonic u)
    (hk : g.avg u = 0) (x : Point d) (hx : u x ≠ 0) (n : ℕ) :
    ∃ y ∈ box d (32*d*n), (2:ℝ)^n * |u x| ≤ |u (x+y)| := by
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨y,hy,hh⟩ := ih
    obtain ⟨z,hz,hz'⟩ := g.double hd hu hk (x+y)
      (abs_pos.mp (lt_of_lt_of_le (by have := abs_pos.mpr hx; positivity) hh))
    refine ⟨y+z,by rw [Nat.mul_succ]; exact add_box hy hz,?_⟩
    rw [← add_assoc, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left hh (by norm_num)).trans hz'.le

/-- The rate and multiplicity cost are fixed before choosing the function.
Only the onset radius may depend on its first nonzero value. -/
theorem kernel_mass (hd : 0 < d) (hs : Separated d) :
    ∃ η : ℝ, 0 < η ∧ ∃ A : ℕ, ∀ (g : Generator d) (v : Point d → ℝ),
      Harmonic v → g.avg v = 0 → (∃ x, v x ≠ 0) →
      ∃ L : ℕ, ∀ R ≥ L, R ^ K d ≤ A * (largeSites v η R).card := by
  obtain ⟨B,C,_,hC,hpack⟩ := hs
  have h2 : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨k,hk⟩ := exists_nat_gt ((C+2)/log 2)
  have hc := (div_lt_iff₀ h2).mp hk
  let T := 32*d*k+2
  have ht : 0 < T := by unfold T; omega
  let η : ℝ := 1 / (2*T)
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η,hη,(2*T)^K d * B,?_⟩
  rintro g v hv hz ⟨x,hx⟩
  obtain ⟨n,hn⟩ := box_exhaust x
  obtain ⟨m,hm⟩ := exists_nat_gt (-log |v x|)
  refine ⟨(n+m+3)*T,fun R hR => ?_⟩
  let N := R / T
  have hN : n+m+3 ≤ N := (Nat.le_div_iff_mul_le ht).mpr hR
  have hlow : T*N ≤ R := Nat.mul_div_le _ _
  have hhigh : R ≤ 2*T*N := by
    have h := (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self N)
    rw [Nat.succ_mul,mul_comm N] at h
    have := Nat.le_mul_of_pos_right T (show 0 < N by omega)
    rw [mul_assoc]
    omega
  obtain ⟨y,hy,hy'⟩ := g.grow hd hv hz x hx (k*N)
  have hpos : v (x+y) ≠ 0 := abs_pos.mp
    (lt_of_lt_of_le (by have := abs_pos.mpr hx; positivity) hy')
  obtain ⟨S,_,hsize,hl⟩ := hpack v hv _ hpos N 1 (by decide) (by omega)
  rw [one_pow,mul_one] at hsize
  have hsub : S ⊆ largeSites v η R := by
    intro z hz'
    obtain ⟨hb,hb'⟩ := hl z hz'
    refine mem_filter.mpr ⟨?_,?_⟩
    · have h := add_box hb (add_box (box_mono (show n ≤ N by omega) hn) hy)
      rw [sub_add_cancel] at h
      apply box_mono _ h
      refine le_trans ?_ hlow
      unfold T
      rw [add_mul,← mul_assoc (32*d)]
      omega
    · rw [Real.norm_eq_abs]
      refine lt_of_le_of_lt (le_trans ?_ (mul_le_mul_of_nonneg_left hy'
        (exp_pos (-C*N)).le)) hb'
      have hb : η * R ≤ (N : ℝ) := by
        unfold η
        rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm]
        exact_mod_cast hhigh
      have hm' : -log |v x| ≤ (N : ℝ) := hm.le.trans (by exact_mod_cast (by omega : m ≤ N))
      have he : (2:ℝ)^(k*N) = exp (((k*N:ℕ):ℝ)*log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [he, ← Real.exp_log (abs_pos.mpr hx), ← exp_add, ← exp_add, exp_le_exp]
      push_cast
      linarith only [hb,hm',mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg N)]
  refine (Nat.pow_le_pow_left hhigh _).trans ?_
  rw [mul_pow,mul_assoc]
  exact Nat.mul_le_mul_left _ (hsize.trans (Nat.mul_le_mul_left _ (card_le_card hsub)))

end CriticalLattice.Filtering
