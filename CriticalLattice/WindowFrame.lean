import CriticalLattice.WindowClip

/-!
# Summation of Gaussian windows in shells

The supplied projections are evaluated on the negative sites only, before
truncation. The bands can be any finite measurable cover of the pairs with
overlapping spatial cutoffs. Neither their disjointness nor regularity in
the first variable is required.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace CriticalLattice.Filtering.Window
variable {d : ℕ} {v : Point d → ℝ} {n h L r R : ℕ}


open MeasureTheory Filter
variable {α ι : Type} [MeasurableSpace α] {μ : Measure α} {S : Finset ι}
  {G : Set α} {c A q W : ℝ} {k : ℕ}

/-- The local data for one scale. The band mass involves the cut level T.
For the paper this is D²/V and the exponent p is 2/(d−2). -/
structure Frame (μ : Measure α) (G : Set α) (S : Finset ι) (c A q W : ℝ) (k : ℕ) where
  T : ℝ
  positive : 0 < T
  p : ℝ
  excess : 0 < p
  h : ι → α → ℝ
  g : ι → α → ℝ
  measurable : ∀ i ∈ S, Measurable (h i)
  mass : ∀ a ∈ G, 9*c ≤ ∑ i ∈ S, (h i a)^2
  error : ∀ a ∈ G, ∑ i ∈ S, (h i a - g i a)^2 ≤ c
  curve : ∀ a ∈ G, ∑ i ∈ S, ((g i a)^2)^p * (g i a)^2 ≤ T^p*c
  J : Finset ℕ
  band : α → ℕ → Set α
  meas : ∀ a ∈ G, ∀ j ∈ J, MeasurableSet (band a j)
  cover : ∀ a ∈ G, ∀ b ∈ G, 0 < ∑ i ∈ S, |h i a * h i b| → ∃ j ∈ J, b ∈ band a j
  overlap : ∀ a ∈ G, ∀ j ∈ J, ∀ b ∈ G, b ∈ band a j → ∑ i ∈ S, |h i a * h i b| ≤ A*q^j
  size : ∀ a ∈ G, ∀ j ∈ J, T*μ.real (band a j) ≤ A*(j:ℝ)^k * W

def series (k : ℕ) (q : ℝ) : ℝ := ∑' j : ℕ, (j:ℝ)^k*q^j

theorem series_nonneg (k : ℕ) (hq : 0 < q) : 0 ≤ series k q :=
  tsum_nonneg (fun j => by positivity)

namespace Frame
variable (F : Frame μ G S c A q W k) [IsFiniteMeasure μ]

def retained (i : ι) (a : α) : ℝ := clip F.T (F.h i a)

theorem integ (i : ι) (hi : i ∈ S) : Integrable (F.retained i) μ := by
  have hm : Measurable (F.retained i) :=
    ((F.measurable i hi).pow_const (2:ℕ)).min measurable_const
  apply (integrable_const (4*F.T)).mono' hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro a
  rw [Real.norm_eq_abs, retained, abs_of_nonneg (clip_nonneg F.positive _)]
  exact min_le_right _ _

theorem total (hG : ∀ᵐ a ∂μ, a ∈ G) :
    μ.real Set.univ * c ≤ ∫ a, ∑ i ∈ S, F.retained i a ∂μ := by
  suffices h : (∫ _a, c ∂μ) ≤ ∫ a, ∑ i ∈ S, F.retained i a ∂μ by
    simpa only [integral_const,smul_eq_mul] using h
  apply integral_mono_ae (integrable_const _) (integrable_finsetSum S F.integ)
  filter_upwards [hG] with a ha
  exact retain_sum F.positive F.excess (fun i => F.h i a) (fun i => F.g i a)
    (F.mass a ha) (F.error a ha) (F.curve a ha)

def term (a : α) (j : ℕ) : α → ℝ :=
  (F.band a j).indicator (fun _ => 4*F.T*(A*q^j))

omit [IsFiniteMeasure μ] in
theorem pair (hA : 0 < A) (hq : 0 < q) {a b : α} (ha : a ∈ G) (hb : b ∈ G) :
    ∑ i ∈ S, F.retained i a * F.retained i b ≤ ∑ j ∈ F.J, F.term a j b := by
  have ht := F.positive
  have hn (j : ℕ) (_ : j ∈ F.J) : 0 ≤ F.term a j b :=
    Set.indicator_nonneg (fun _ _ => by positivity) _
  refine (sum_le_sum (s:=S) (fun i _ => clip_product ht (F.h i a) (F.h i b))).trans ?_
  rw [← mul_sum]
  by_cases h : 0 < ∑ i ∈ S, |F.h i a * F.h i b|
  · obtain ⟨j,hj,hb'⟩ := F.cover a ha b hb h
    refine le_trans ?_ (single_le_sum hn hj)
    rw [term,Set.indicator_of_mem hb']
    exact mul_le_mul_of_nonneg_left (F.overlap a ha j hj b hb hb') (by positivity)
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt h))
    (sum_nonneg hn)

theorem row (hG : ∀ᵐ a ∂μ, a ∈ G) (hA : 0 < A) (hq : 0 < q) (hq' : q < 1) (hW : 0 ≤ W)
    {a : α} (ha : a ∈ G) :
    (∫ b, ∑ i ∈ S, F.retained i a * F.retained i b ∂μ) ≤ 4*A^2 * W * series k q := by
  have ih (j : ℕ) (hj : j ∈ F.J) : Integrable (F.term a j) μ :=
    (integrable_const _).indicator (F.meas a ha j hj)
  have hs : Summable (fun j : ℕ => (j:ℝ)^k*q^j) :=
    summable_pow_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_eq_abs, abs_of_pos hq])
  refine (integral_mono_ae
    (integrable_finsetSum S (f:=fun i b => F.retained i a * F.retained i b)
      (fun i hi => (F.integ i hi).const_mul _))
    (integrable_finsetSum F.J ih) (hG.mono (fun _ hb => F.pair hA hq ha hb))).trans ?_
  rw [integral_finsetSum F.J ih]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum F.J (fun j _ => by positivity)) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  rw [term,integral_indicator (F.meas a ha j hj), setIntegral_const, smul_eq_mul]
  calc
    _ = F.T * μ.real (F.band a j) * (4 * A * q^j) := by ring
    _ ≤ A*(j:ℝ)^k * W * (4 * A * q^j) :=
      mul_le_mul_of_nonneg_right (F.size a ha j hj) (by positivity)
    _ = _ := by ring


theorem square (hG : ∀ᵐ a ∂μ, a ∈ G) (hA : 0 < A) (hq : 0 < q) (hq' : q < 1) (hW : 0 ≤ W) :
    (∫ a, (∫ b, ∑ i ∈ S, F.retained i a * F.retained i b ∂μ) ∂μ)
      ≤ μ.real Set.univ * (4*A^2 * W * series k q) := by
  have hf (a : α) :
      (∫ b, ∑ i ∈ S, F.retained i a * F.retained i b ∂μ) =
       ∑ i ∈ S, F.retained i a * ∫ b, F.retained i b ∂μ := by
    rw [integral_finsetSum S (f:=fun i b => F.retained i a * F.retained i b)
      (fun i hi => (F.integ i hi).const_mul _)]
    exact sum_congr rfl fun i _ => integral_const_mul _ _
  have hfi : Integrable (fun a => ∫ b, ∑ i ∈ S, F.retained i a * F.retained i b ∂μ) μ := by
    simp_rw [hf]
    exact integrable_finsetSum S (fun i hi => (F.integ i hi).mul_const _)
  have h := integral_mono_ae hfi (integrable_const _)
    (hG.mono (fun _ ha => F.row hG hA hq hq' hW ha))
  simpa only [integral_const,smul_eq_mul] using h

end Frame

end CriticalLattice.Filtering.Window
