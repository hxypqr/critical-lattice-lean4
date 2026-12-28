import CriticalLattice.WindowZero

/-!
# Retaining negative mass after curvature and projection estimates

We cap squared amplitudes continuously. The proxy g may be complex in the
frequency calculation. Only its absolute values enter these inequalities.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace CriticalLattice.Filtering.Window
variable {d : ℕ} {v : Point d → ℝ} {n h L r R : ℕ}


variable {α ι : Type} {p T c : ℝ} {S : Finset ι}

def clip (T x : ℝ) : ℝ := min (x^2) (4*T)

theorem clip_nonneg (ht : 0 < T) (x : ℝ) : 0 ≤ clip T x :=
  le_min (sq_nonneg _) (by positivity)

theorem clip_le (ht : 0 < T) (x : ℝ) : clip T x ≤ 2 * √T * |x| := by
  have hs := sq_sqrt ht.le
  unfold clip
  rcases le_total |x| (2*√T) with h|h
  · refine (min_le_left _ _).trans ?_
    simpa [← pow_two] using mul_le_mul_of_nonneg_right h (abs_nonneg x)
  · refine (min_le_right _ _).trans ?_
    exact le_trans (le_of_eq (by nlinarith only [hs] : 4*T = 2*√T*(2*√T)))
      (mul_le_mul_of_nonneg_left h (by positivity))

theorem clip_product (ht : 0 < T) (x y : ℝ) :
    clip T x * clip T y ≤ 4*T * |x*y| := by
  refine (mul_le_mul (clip_le ht x) (clip_le ht y) (clip_nonneg ht y) (by positivity)).trans_eq ?_
  rw [abs_mul]
  calc
    _ = 4*(√T)^2*(|x| * |y|) := by ring
    _ = _ := by rw [sq_sqrt ht.le]

theorem clip_retain (ht : 0 < T) (hp : 0 < p) (x y : ℝ) :
    T^p*x^2 ≤ T^p*clip T x + 4*T^p*(x-y)^2 + 4*(y^2)^p*y^2 := by
  have hn : 0 ≤ 4*(y^2)^p*y^2 := by positivity
  have he : 0 ≤ T^p*clip T x := mul_nonneg (by positivity) (clip_nonneg ht _)
  by_cases h : x^2 ≤ 4*T
  · rw [clip,min_eq_left h]
    linarith only [hn, show 0 ≤ 4*T^p*(x-y)^2 by positivity]
  by_cases hy : T ≤ y^2
  · have h' := mul_le_mul_of_nonneg_right (rpow_le_rpow ht.le hy hp.le) (sq_nonneg y)
    have h'' := mul_le_mul_of_nonneg_left
      (show x^2 ≤ 2*(x-y)^2 + 2*y^2 by nlinarith [sq_nonneg (x-2*y)])
      (by positivity : 0 ≤ T^p)
    linarith only [h',h'',he,hn,show 0 ≤ T^p*(x-y)^2 by positivity]
  · have h' : x^2 ≤ 4*(x-y)^2 := by nlinarith [sq_nonneg (x-2*y)]
    linarith only [hn,he,mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ T^p)]

theorem retain_sum (ht : 0 < T) (hp : 0 < p) (x y : ι → ℝ)
    (hm : 9*c ≤ ∑ i ∈ S, x i ^ 2)
    (he : ∑ i ∈ S, (x i - y i)^2 ≤ c)
    (hy : ∑ i ∈ S, (y i ^ 2)^p*y i^2 ≤ T^p*c) :
    c ≤ ∑ i ∈ S, clip T (x i) := by
  have h := sum_le_sum (s:=S) fun i _ => clip_retain ht hp (x i) (y i)
  simp only [sum_add_distrib,← mul_sum,show ∀ a b : ℝ, 4*a*b = 4*(a*b) from fun _ _ => by ring] at h
  have ht' : 0 < T^p := by positivity
  apply (mul_le_mul_iff_right₀ ht').mp
  linarith only [h,hy,mul_le_mul_of_nonneg_left hm ht'.le,mul_le_mul_of_nonneg_left he ht'.le]

end CriticalLattice.Filtering.Window
