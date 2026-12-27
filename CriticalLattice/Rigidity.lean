import CriticalLattice.Growth

noncomputable section
namespace CriticalLattice
open Finset
open scoped Classical
variable {d n m R : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {u : Point d → E}

omit [NormedSpace ℝ E] in
lemma iterative_gain (x : Point d) (r : ℕ) (hr : x ∈ box d r) (hx : 0 < ‖u x‖)
    {c : ℝ} (hc : 1 < c)
    (hgain : ∀ x : Point d, 0 < ‖u x‖ → ∃ a ∈ box d n, c * ‖u x‖ < ‖u (x+a)‖)
    (m : ℕ) : ∃ y ∈ box d (r + m*n), c^m * ‖u x‖ ≤ ‖u y‖ := by
  have hc' : 0 < c := by linarith
  induction m with
  | zero => exact ⟨x,by simpa using hr,by simp⟩
  | succ m ih =>
    obtain ⟨y,hy,he⟩ := ih
    obtain ⟨a,ha,h⟩ := hgain y (lt_of_lt_of_le (by positivity) he)
    refine ⟨y+a,?_,?_⟩
    · rw [Nat.succ_mul,← Nat.add_assoc]
      exact add_box hy ha
    · rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left he hc'.le).trans h.le

omit [NormedSpace ℝ E] in
lemma incompatible_gain (hz : ZeroType u) (hn : 0 < n) {c : ℝ} (hc : 1 < c)
    (hgain : ∀ x : Point d, 0 < ‖u x‖ → ∃ a ∈ box d n, c * ‖u x‖ < ‖u (x+a)‖) : u = 0 := by
  funext x
  change u x = 0
  by_contra h
  have hx := norm_pos_iff.mpr h
  let ε := Real.log c / (2*n)
  have he : 0 < ε := div_pos (Real.log_pos hc) (by positivity)
  have hc' : 0 < c := by linarith
  let b := Real.exp (ε*n)
  have hb : 1 < b := Real.one_lt_exp_iff.mpr (by positivity)
  have hc2 : b*b = c := by
    dsimp [b, ε]
    rw [← Real.exp_add]
    apply Eq.trans _ (Real.exp_log hc')
    congr 1
    have : (n:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  obtain ⟨R₀,h₀⟩ := hz ε he
  obtain ⟨r,hr⟩ := box_exhaust x
  let t := R₀ + r
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (Real.exp (ε*t) / ‖u x‖) hb
  obtain ⟨y,hy,hb'⟩ := iterative_gain x t (box_mono (by unfold t;omega) hr) hx hc hgain m
  have he' := h₀ (t+m*n) (by unfold t;omega) y hy
  have heq : Real.exp (ε * ((t+m*n : ℕ):ℝ)) = b^m * Real.exp (ε*t) := by
    dsimp [b]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [heq] at he'
  rw [← hc2, mul_pow, mul_assoc] at hb'
  have hineq := (le_of_mul_le_mul_left (hb'.trans he') (pow_pos (by linarith : 0 < b) m))
  exact ((div_lt_iff₀ hx).mp hm).not_ge hineq

/-- A zero in each translate of a fixed finite set suffices for uniqueness.
No analytic classification theorem or annihilator is needed here. -/
theorem uniform_holes (hd : 3 ≤ d) (hu : Harmonic u) (hz : ZeroType u)
    (s : Finset (Point d)) (hs : ∀ x, ∃ z ∈ s, u (x+z) = 0) : u = 0 := by
  obtain ⟨n,hn,w⟩ := Walk.uniform s
  have hd' : 0 < d := by omega
  apply incompatible_gain hz hn (show 1 < 1+1/((2:ℝ)*d)^n by
    exact lt_add_of_pos_right _ (by positivity))
  intro x hx
  obtain ⟨z,hz,he⟩ := hs x
  exact hu.escape hd x hx (w z hz) he

theorem sparse_zero (hd : 3 ≤ d) (hu : Harmonic u) (hz : ZeroType u)
    (hs : PlaneSupported u) : u = 0 := by
  obtain ⟨ps,hps⟩ := hs
  apply uniform_holes hd hu hz (box d ps.card)
  intro x
  obtain ⟨z,hb,he⟩ := exists_hole hd ps x
  exact ⟨z,hb,by_contra fun h => he (hps _ h)⟩

/-- Uniqueness in all three statements of the critical inverse theorem. -/
theorem decomposition_unique (hd : 3 ≤ d) {w v w' v' : Point d → E}
    (hw : Harmonic w) (hw' : Harmonic w') (hz : ZeroType w) (hz' : ZeroType w')
    (hv : PlaneSupported v) (hv' : PlaneSupported v') (he : w + v = w' + v') :
    w = w' ∧ v = v' := by
  have heq : w-w' = v'-v := by
    calc
      _ = w+v - (w'+v) := by abel
      _ = v'-v := by rw [he]; abel
  have eq := sub_eq_zero.mp (sparse_zero hd (hw.sub hw') (hz.sub hz')
    (show PlaneSupported (w-w') from heq.symm ▸ (hv'.sub hv)))
  rw [eq] at he
  exact ⟨eq,add_left_cancel he⟩

theorem constant_unique (hd : 3 ≤ d) {c c' : E} {v v' : Point d → E}
    (hv : PlaneSupported v) (hv' : PlaneSupported v')
    (he : (fun _ => c) + v = (fun _ => c') + v') : c = c' ∧ v = v' := by
  obtain ⟨h,h'⟩ := decomposition_unique hd (harmonic_const c) (harmonic_const c')
    (zeroType_const c) (zeroType_const c') hv hv' he
  exact ⟨congrFun h 0,h'⟩

end CriticalLattice
