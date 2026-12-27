import CriticalLattice.Average

/-! The geometric-series inverse is defined pointwise, so the inverses
on different weighted spaces agree by construction. -/
noncomputable section
open Finset Real Filter Topology
namespace CriticalLattice.Filtering.Generator
variable {d : ℕ} {u v : Point d → ℝ} {a : ℝ} (G : Generator d)

def iter (u : Point d → ℝ) : ℕ → Point d → ℝ
  | 0 => u
  | n+1 => G.err (iter u n)

def inverse (u : Point d → ℝ) : Point d → ℝ :=
  fun x => ∑' n, G.iter u n x

theorem iter_harmonic (hu : Harmonic u) (n : ℕ) : Harmonic (G.iter u n) := by
  induction n with
  | zero => exact hu
  | succ n ih => exact ih.sub (G.harmonic ih)

theorem iter_bound (hu : Harmonic u) (ha : a ≤ cutoff d) {C : ℝ} (hC : 0 < C)
    (hb : ∀ R : ℕ, ∀ x ∈ box d R, |u x| ≤ C * exp (a*R)) (n R : ℕ) (x : Point d)
    (hx : x ∈ box d R) : |G.iter u n x| ≤ C*(1/2)^n * exp (a*R) := by
  induction n generalizing R x with
  | zero => simpa only [iter,pow_zero,mul_one] using hb R x hx
  | succ n ih =>
    rw [pow_succ, ← mul_assoc,mul_one_div]
    exact G.pointwise (G.iter_harmonic hu n) ha (by positivity) ih R x hx

theorem series (hu : Harmonic u) (ha : a ≤ cutoff d) (hb : X a u) (x : Point d) :
    HasSum (fun n => G.iter u n x) (G.inverse u x) := by
  obtain ⟨C,hC,hb⟩ := hb
  obtain ⟨R,hx⟩ := box_exhaust x
  have h := ((hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num)).mul_left
    C).mul_right (exp (a*R))
  apply Summable.hasSum
  exact h.summable.of_norm_bounded fun n => by
    rw [Real.norm_eq_abs]
    exact G.iter_bound hu ha hC hb n R x hx

theorem bound_inverse (hu : Harmonic u) (ha : a ≤ cutoff d) (hb : X a u) :
    X a (G.inverse u) := by
  obtain ⟨C,hC,hb⟩ := hb
  refine ⟨C*2,by positivity,fun R x hx => ?_⟩
  have h := ((hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num)).mul_left
    C).mul_right (exp (a*R))
  have he := (G.series hu ha ⟨C,hC,hb⟩ x).summable.norm
  rw [← Real.norm_eq_abs,inverse]
  apply (norm_tsum_le_tsum_norm he).trans
  refine (he.tsum_le_tsum (fun n => ?_) h.summable).trans_eq ?_
  · rw [Real.norm_eq_abs]
    exact G.iter_bound hu ha hC hb n R x hx
  · convert h.tsum_eq using 1
    norm_num

theorem harmonic_inverse (hu : Harmonic u) (ha : a ≤ cutoff d) (hb : X a u) :
    Harmonic (G.inverse u) := by
  intro x
  have h₁ := (G.series hu ha hb x).mul_left ((2:ℝ)*d)
  have h₂ := hasSum_sum (s:=univ) (f:=fun i : Fin d => fun n =>
    G.iter u n (x+axis i) + G.iter u n (x-axis i))
    (a:=fun i => G.inverse u (x+axis i) + G.inverse u (x-axis i))
    (fun i _ => (G.series hu ha hb _).add (G.series hu ha hb _))
  have he (n) : (2:ℝ)*d*G.iter u n x =
      ∑ i, (G.iter u n (x+axis i) + G.iter u n (x-axis i)) :=
    G.iter_harmonic hu n x
  simp only [he] at h₁
  exact h₁.unique h₂

theorem avg_inverse (hu : Harmonic u) (ha : a ≤ cutoff d) (hb : X a u) :
    G.avg (G.inverse u) = u := by
  funext x
  have h₁ := G.series hu ha hb x
  have h₂ := (hasSum_sum (s:=G.steps) (f:=fun z n => G.iter u n (x+z))
    (a:=fun z => G.inverse u (x+z)) (fun z _ => G.series hu ha hb _)).div_const
    (G.steps.card:ℝ)
  have ht : HasSum (fun n => G.iter u (n+1) x) (G.inverse u x - G.avg (G.inverse u) x) :=
    h₁.sub h₂
  have he := h₁.summable.tsum_eq_zero_add
  rw [h₁.tsum_eq,ht.tsum_eq,iter] at he
  linarith

theorem kernel (hu : Harmonic u) (ha : a ≤ cutoff d) (hb : X a u)
    (hz : G.avg u = 0) : u = 0 := by
  have hi (n : ℕ) : G.iter u n = u := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iter,ih]
      change u - G.avg u = u
      rw [hz,sub_zero]
  funext x
  have h := (G.series hu ha hb x).summable.tendsto_atTop_zero
  simp only [hi] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

theorem inverse_avg (hu : Harmonic u) (ha : a ≤ cutoff d) (hb : X a u) :
    G.inverse (G.avg u) = u := by
  have h := G.harmonic hu
  have h' := G.bounded hb
  apply sub_eq_zero.mp
  apply G.kernel ((G.harmonic_inverse h ha h').sub hu) ha ((G.bound_inverse h ha h').sub hb)
  rw [map_sub,G.avg_inverse h ha h',sub_self]

theorem lower_rate (hu : Harmonic u) (hb : X (cutoff d) u)
    (ha : a ≤ cutoff d) (hv : X a (G.avg u)) : X a u := by
  exact (G.inverse_avg hu le_rfl hb) ▸ G.bound_inverse (G.harmonic hu) ha hv

theorem zero_inverse (hd : 0 < d) (hu : Harmonic u) (hz : ZeroType u) :
    ZeroType (G.inverse u) := by
  apply zero_of_X
  intro a ha
  have ht := of_zero hz (lt_min ha (cutoff_pos hd))
  exact (G.bound_inverse hu (min_le_right _ _) ht).mono (min_le_left _ _)

end CriticalLattice.Filtering.Generator
