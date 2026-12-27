import CriticalLattice.Finish

/-! The free-axis amplification mechanism for a single direction. -/
noncomputable section
namespace CriticalLattice.Amplification
open Finset
open scoped Classical
variable {d r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Recurrence (d : ℕ) (f : ℤ → E) : Prop :=
  ∀ t, ((2:ℝ)*d) • f t = f (t+1) + f (t-1)

lemma ray (hd : 3 ≤ d) {f : ℤ → E} (hf : Recurrence d f)
    (h₁ : 2 * ‖f 0‖ ≤ ‖f 1‖) (n : ℕ) :
    (2:ℝ)^n * ‖f 0‖ ≤ ‖f n‖ ∧ 2 * ‖f n‖ ≤ ‖f (n+1 : ℕ)‖ := by
  have hh : (3:ℝ) ≤ d := by exact_mod_cast hd
  induction n with
  | zero => exact ⟨by simp,by simpa using h₁⟩
  | succ n ih =>
    constructor
    · rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih.1 (by norm_num : (0:ℝ) ≤ 2)).trans ih.2
    have h := congrArg norm (hf (n+1 : ℕ))
    rw [norm_smul,Real.norm_of_nonneg (by positivity)] at h
    have h' := h.trans_le (norm_add_le _ _)
    rw [show (↑(n+1:ℕ) : ℤ)-1 = (n:ℤ) by omega,
        show (↑(n+1:ℕ) : ℤ)+1 = (↑(n+1+1:ℕ) : ℤ) by omega] at h'
    nlinarith [norm_nonneg (f (n:ℤ)),norm_nonneg (f (n+1:ℕ)),ih.2]

theorem choose_ray (hd : 3 ≤ d) {f : ℤ → E} (hf : Recurrence d f) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ n : ℕ, (2:ℝ)^n * ‖f 0‖ ≤ ‖f (σ*n)‖ := by
  by_cases hp : 2 * ‖f 0‖ ≤ ‖f 1‖
  · exact ⟨1,.inl rfl,fun n => by simpa using (ray hd hf hp n).1⟩
  let g := fun j : ℤ => f (-j)
  have hg : Recurrence d g := by
    intro t
    dsimp [g]
    rw [hf,add_comm (f _),show -(t+1) = -t-1 by ring,show -(t-1) = -t+1 by ring]
  have hn : 2*‖g 0‖ ≤ ‖g 1‖ := by
    have h := congrArg norm (hf 0)
    rw [norm_smul,Real.norm_of_nonneg (by positivity)] at h
    have h' := h.trans_le (norm_add_le _ _)
    simp only [zero_add,zero_sub] at h'
    simp only [g,neg_zero]
    have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [norm_nonneg (f 0)]
  exact ⟨-1,.inr rfl,fun n => by simpa [g] using (ray hd hg hn n).1⟩

/-- Independent motion on one free axis and r transverse lattice steps. -/
def grid (a : Point d) (L : Point r →+ Point d) (q : ℤ × Point r) : Point d :=
  q.1 • a + L q.2

/-- Every additive lattice embedding has a finite quantitative expansion
constant. No bound on the actual coordinate matrix is assumed. -/
theorem grid_bound (a : Point d) (L : Point r →+ Point d) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, ∀ t : ℤ, -(n:ℤ) ≤ t → t ≤ n → ∀ z ∈ box r n,
      grid a L (t,z) ∈ box d (C*n) := by
  let size := fun w : Point d => ∑ j, (w j).natAbs
  have bound (w : Point d) (j) : |w j| ≤ (size w : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (single_le_sum (f:=fun i => (w i).natAbs) (fun _ _ => Nat.zero_le _)
      (mem_univ j))
  refine ⟨1 + size a + ∑ i, size (L (axis i)),by omega,fun n t ht ht' z hz => ?_⟩
  have he : z = ∑ i, z i • axis i := by
    funext j
    rw [Finset.sum_apply]
    simp [axis,Pi.single_apply]
  have hL : L z = ∑ i, z i • L (axis i) := by
    conv => lhs; rw [he]
    rw [map_sum]
    exact sum_congr rfl fun i _ => map_zsmul _ _ _
  rw [mem_box]
  intro j
  rw [← abs_le]
  change |(t • a + L z) j| ≤ _
  rw [Pi.add_apply,hL,Finset.sum_apply,Pi.smul_apply,zsmul_eq_mul]
  have h₀ : |t * a j| ≤ (size a:ℤ)*n := by
    rw [abs_mul,mul_comm]
    exact mul_le_mul (bound a j) (abs_le.mpr ⟨ht,ht'⟩) (abs_nonneg _) (by positivity)
  have h₁ : |∑ i, (z i • L (axis i)) j| ≤
      ∑ i, (size (L (axis i)):ℤ)*n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [Pi.smul_apply,zsmul_eq_mul,abs_mul,mul_comm]
    exact mul_le_mul (bound _ _) (abs_le.mpr (mem_box.mp hz i)) (abs_nonneg _) (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add h₀ h₁).trans ?_)
  rw [← sum_mul, ← add_mul]
  push_cast
  gcongr
  omega

end CriticalLattice.Amplification
