import CriticalLattice.WindowConcentration

/-! Midpoint identities for the Gaussian windows, and the bad-ball
selection used before the second frequency localization. -/
noncomputable section
open Finset Real
open scoped Classical
namespace CriticalLattice.Filtering.Window
variable {d : ℕ} {v : Point d → ℝ} {n h L r R : ℕ}



variable {u : Point d → ℝ} {a b : Fin d → ℝ}

def midpointCenter (a b : Fin d → ℝ) (i : Fin d) := (a i + b i)/2

def separation (a b : Fin d → ℝ) := ∑ i, (a i - b i)^2

theorem midpoint_distance (x : Point d) (a b : Fin d → ℝ) :
    distanceSq x a + distanceSq x b =
      2 * distanceSq x (midpointCenter a b) + separation a b / 2 := by
  unfold distanceSq separation midpointCenter
  rw [mul_sum,Finset.sum_div,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

def affinity (u : Point d → ℝ) (r : ℕ) (a b : Fin d → ℝ) (x : Point d) :=
  √(weight u r a x * weight u r b x)

def factor (u : Point d → ℝ) (r : ℕ) (a b : Fin d → ℝ) :=
  exp (-(16 * height u (2*r) / (r:ℝ)^2 * separation a b / 4))

theorem affinity_eq (u : Point d → ℝ) (r : ℕ) (a b : Fin d → ℝ) (x : Point d) :
    affinity u r a b x = factor u r a b * weight u r (midpointCenter a b) x := by
  have hs : weight u r a x * weight u r b x =
      (factor u r a b * weight u r (midpointCenter a b) x)^2 := by
    unfold weight factor
    rw [mul_pow,mul_pow, sq (exp _),sq (exp _),←exp_add,←exp_add]
    calc
      _ = ((u x)^2)^2 * exp (-(16 * height u (2*r) / (r:ℝ)^2 *
          (distanceSq x a + distanceSq x b))) := by
        rw [mul_add,neg_add,exp_add]
        ring
      _ = _ := by
        rw [midpoint_distance, mul_left_comm (exp _), ← exp_add]
        congr 2
        ring
  rw [affinity,hs,factor,sqrt_sq (mul_nonneg (exp_pos _).le (weight_nonneg ..))]

def affinitySum (u : Point d → ℝ) (r : ℕ) (a b : Fin d → ℝ) :=
  ∑ x ∈ box d (4*r), affinity u r a b x

theorem affinity_total (u : Point d → ℝ) (r : ℕ) (a b : Fin d → ℝ) :
    affinitySum u r a b = factor u r a b * totalWeight u r (midpointCenter a b) := by
  simp only [affinitySum, affinity_eq, totalWeight, mul_sum]

theorem midpoint_law (u : Point d → ℝ) (r : ℕ) (a b : Fin d → ℝ) (x : Point d) :
    affinity u r a b x / affinitySum u r a b =
      weight u r (midpointCenter a b) x / totalWeight u r (midpointCenter a b) := by
  rw [affinity_eq,affinity_total,factor,mul_div_mul_left _ _ (exp_pos _).ne']

theorem affinity_le (u : Point d → ℝ) (r : ℕ) (a b : Fin d → ℝ) :
    affinitySum u r a b ^ 2 ≤ totalWeight u r a * totalWeight u r b := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (box d (4*r))
    (fun x => √(weight u r a x)) (fun x => √(weight u r b x))
  simpa only [affinitySum,affinity,totalWeight,Real.sqrt_mul (weight_nonneg ..),
    sq_sqrt (weight_nonneg ..)] using h

/-- No disjointness is needed. In the application, the three weights are
mass in a ball, mass in its enlargement, and enlarged mass off the slab.
The last inequality follows from bounded multiplicity and the slab bound. -/
theorem choose_ball {ι : Type} {S : Finset ι} {x y z : ι → ℝ} {C ε : ℝ}
    (hC : 0 < C) (he : 0 < ε)
    (hy : ∀ i ∈ S, 0 ≤ y i) (hz : ∀ i ∈ S, 0 ≤ z i)
    (hs : ε * ∑ i ∈ S, y i + C * ∑ i ∈ S, z i < ε*C * ∑ i ∈ S, x i) :
    ∃ i ∈ S, 0 < x i ∧ y i ≤ C*x i ∧ z i ≤ ε*x i := by
  by_contra! h
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib] at hs
  apply hs.not_ge
  apply sum_le_sum
  intro i hi
  have hy' := mul_nonneg he.le (hy i hi)
  have hz' := mul_nonneg hC.le (hz i hi)
  rcases le_or_gt (x i) 0 with hx|hx
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg he.le hC.le) hx).trans
      (add_nonneg hy' hz')
  rcases le_or_gt (y i) (C*x i) with hyi|hyi
  · rw [mul_comm ε C, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (h i hi hx hyi).le hC.le).trans (le_add_of_nonneg_left hy')
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hyi.le he.le).trans (le_add_of_nonneg_right hz')

def law (u : Point d → ℝ) (r : ℕ) (a : Fin d → ℝ) (x : Point d) :=
  weight u r a x / totalWeight u r a

theorem law_nonneg (u : Point d → ℝ) (r : ℕ) (a : Fin d → ℝ) (x : Point d) :
    0 ≤ law u r a x := div_nonneg (weight_nonneg ..) (sum_nonneg (fun _ _ => weight_nonneg ..))

theorem law_sum (ha : 0 < totalWeight u r a) :
    ∑ x ∈ box d (4*r), law u r a x = 1 := by
  unfold law
  rw [← Finset.sum_div]
  exact div_self ha.ne'

theorem midpoint_sq (ha : 0 < totalWeight u r a) (hb : 0 < totalWeight u r b)
    (hh : totalWeight u r a * totalWeight u r b ≤ 4 * affinitySum u r a b ^ 2)
    (x : Point d) :
    law u r (midpointCenter a b) x ^ 2 ≤ 4 * law u r a x * law u r b x := by
  have hpos : 0 < affinitySum u r a b ^ 2 := by
    have h := (mul_pos ha hb).trans_le hh
    linarith only [h]
  rw [law, ← midpoint_law,div_pow,affinity,sq_sqrt
    (mul_nonneg (weight_nonneg ..) (weight_nonneg ..)),law,law]
  rw [← mul_div_assoc (4:ℝ),div_mul_div_comm,div_le_div_iff₀ hpos (mul_pos ha hb)]
  convert mul_le_mul_of_nonneg_left hh
    (mul_nonneg (weight_nonneg u r a x) (weight_nonneg u r b x)) using 1
  ring

theorem likelihood {m x y t : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : m^2 ≤ 4*x*y) (ht : 0 < t)
    (hl : t^2*y ≤ x ∨ t^2*x ≤ y) : t*m ≤ 2*x + 2*y := by
  have hs := mul_le_mul_of_nonneg_left h (sq_nonneg t)
  rcases hl with hl|hl
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity : 0 ≤ 2*y))
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [hs,mul_le_mul_of_nonneg_left hl hx]
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity : 0 ≤ 2*x))
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [hs,mul_le_mul_of_nonneg_left hl hy]

/-- If the affinity of the normalized endpoint weights is at least one half,
the midpoint law assigns at most 4/t to the part outside the likelihood
slab [1/t²,t²]. -/
theorem slab_tail (ha : 0 < totalWeight u r a) (hb : 0 < totalWeight u r b)
    (hh : totalWeight u r a * totalWeight u r b ≤ 4 * affinitySum u r a b ^ 2)
    {t : ℝ} (ht : 0 < t)
    {S : Finset (Point d)} (hs : S ⊆ box d (4*r))
    (he : ∀ x ∈ S, t^2*law u r b x ≤ law u r a x ∨ t^2*law u r a x ≤ law u r b x) :
    t * (∑ x ∈ S, law u r (midpointCenter a b) x) ≤ 4 := by
  rw [mul_sum]
  refine (sum_le_sum (s:=S) (fun x hx =>
    likelihood (law_nonneg ..) (law_nonneg ..) (law_nonneg ..)
      (midpoint_sq ha hb hh x) ht (he x hx))).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg hs (fun x _ _ =>
    add_nonneg (mul_nonneg (by norm_num) (law_nonneg ..))
      (mul_nonneg (by norm_num) (law_nonneg ..)))).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,law_sum ha,law_sum hb]
  norm_num

end CriticalLattice.Filtering.Window
