import CriticalLattice.WindowRegular

/-! A cubical annulus with a prescribed height gain.
Real radii and a floor at the last step avoid divisibility restrictions. -/

noncomputable section
open Finset Real
open scoped Classical
namespace CriticalLattice.Filtering.Window
variable {d : ℕ} {v : Point d → ℝ} {n h L r R : ℕ}


variable {u : Point d → ℝ} {γ t s : ℝ} {J : ℕ}

theorem max_site (hu : 0 < height u R) : ∃ x ∈ box d R, |u x| = exp (height u R) := by
  rw [height,exp_log (zero_lt_one.trans_le (size_one _ _))]
  have hs : size u R ∈ insert 1 ((box d R).image fun x => |u x|) := max'_mem _ _
  rcases mem_insert.mp hs with h|h
  · simp [height,h] at hu
  exact mem_image.mp h

private theorem step_gain (f : ℕ → ℝ) (a : ℝ) (hJ : 0 < J) (h : a * J ≤ f J - f 0) :
    ∃ j < J, a ≤ f (j+1) - f j := by
  by_contra! bad
  have hh := sum_lt_sum_of_nonempty (show (range J).Nonempty from ⟨0,mem_range.mpr hJ⟩)
    (f:=fun j => f (j+1)-f j) (g:=fun _ => a) (fun j hj => bad j (mem_range.mp hj))
  rw [sum_range_sub, sum_const, card_range,nsmul_eq_mul,mul_comm] at hh
  exact h.not_gt hh

theorem shell_gain (hJ : 0 < J) (hr : 0 < r) (hu : 0 < height u r)
    (hj : height u r ≤ (1-γ)*height u (2*r)) :
    ∃ t : ℝ, r ≤ t ∧ t + r/(J:ℝ) ≤ 2*r ∧
      γ * height u (2*r) / J ≤ height u ⌊t + r/(J:ℝ)⌋₊ - height u ⌊t⌋₊ ∧
      0 < height u ⌊t + r/(J:ℝ)⌋₊ := by
  let f (j : ℕ) := height u ⌊(r:ℝ) + j * ((r:ℝ)/J)⌋₊
  have h₁ : (J:ℝ) * ((r:ℝ)/J) = r := mul_div_cancel₀ _ (by positivity)
  have hf : f J = height u (2*r) := by
    unfold f
    rw [h₁,← two_mul,← Nat.cast_ofNat (n:=2), ← Nat.cast_mul, Nat.floor_natCast]
  have hf' : f 0 = height u r := by simp [f]
  obtain ⟨j,hj',ha⟩ := step_gain f (γ * height u (2*r) / J) hJ (by
    rw [hf,hf',div_mul_cancel₀ _ (by positivity)]
    linarith)
  have he : (r:ℝ) + ((↑(j+1:ℕ)):ℝ) * (r/J) = r+j*((r:ℝ)/J)+r/(J:ℝ) := by push_cast;ring
  unfold f at ha
  rw [he] at ha
  refine ⟨(r:ℝ)+j*((r:ℝ)/J), le_add_of_nonneg_right (by positivity), ?_,ha,?_⟩
  · rw [← he, two_mul]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj') (by positivity)).trans_eq h₁)
  · exact hu.trans_le (height_mono _ (Nat.le_floor (by
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))))

def distanceSq (x : Point d) (a : Fin d → ℝ) := ∑ i, ((x i:ℝ)-a i)^2

theorem distance_nonneg (x : Point d) (a : Fin d → ℝ) : 0 ≤ distanceSq x a :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem distance_far {x : Point d} {a : Fin d → ℝ} (ha : ∀ i, |a i| ≤ 2*r)
    (hx : x ∉ box d (3*r)) : (r:ℝ)^2 ≤ distanceSq x a := by
  simp only [mem_box] at hx
  push Not at hx
  obtain ⟨i,hx⟩ := hx
  have hz : (r:ℝ) ≤ |(x i:ℝ)-a i| := by
    by_cases h : -((3*r:ℕ):ℤ) ≤ x i
    · have hm : 3 * (r:ℝ) < x i := by exact_mod_cast hx h
      exact le_trans (by linarith [(abs_le.mp (ha i)).2]) (le_abs_self _)
    · have hm : (x i:ℝ) < -(3 * (r:ℝ)) := by exact_mod_cast lt_of_not_ge h
      exact le_trans (by linarith [(abs_le.mp (ha i)).1]) (neg_le_abs _)
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg _) hz 2
  rw [sq_abs] at hs
  exact hs.trans (single_le_sum (f:=fun j => ((x j:ℝ)-a j)^2) (fun _ _ => sq_nonneg _)
    (mem_univ i))

theorem center {x : Point d} (hs : 0 ≤ s) (ht : 2*s ≤ t)
    (hx : x ∈ box d ⌊t+s⌋₊) :
    ∃ b : Fin d → ℝ, ∀ a : Fin d → ℝ, (∀ i, |a i - b i| ≤ s) →
      (∀ i, |a i| ≤ t-s) ∧ distanceSq x a ≤ d*(4*s)^2 := by
  let b (i : Fin d) := max (-(t-2*s)) (min (t-2*s) (x i:ℝ))
  have hb (i : Fin d) : -(t-2*s) ≤ b i ∧ b i ≤ t-2*s :=
    ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  refine ⟨b,fun a ha => ⟨fun i => abs_le.mpr ⟨?_,?_⟩,?_⟩⟩
  · linarith [(hb i).1, (abs_le.mp (ha i)).1]
  · linarith [(hb i).2, (abs_le.mp (ha i)).2]
  have h (i : Fin d) : |(x i:ℝ) - a i| ≤ 4*s := by
    have hle := Nat.floor_le (by linarith : 0 ≤ t+s)
    have hl : -(⌊t+s⌋₊:ℝ) ≤ x i := by exact_mod_cast (mem_box.mp hx i).1
    have hu : (x i:ℝ) ≤ ⌊t+s⌋₊ := by exact_mod_cast (mem_box.mp hx i).2
    have hp : (x i:ℝ)-3*s ≤ b i :=
      le_max_of_le_right (le_min (by linarith) (by linarith))
    have hn : b i ≤ (x i:ℝ)+3*s := max_le (by linarith) (min_le_of_right_le (by linarith))
    exact abs_le.mpr ⟨by linarith [(abs_le.mp (ha i)).2],by linarith [(abs_le.mp (ha i)).1]⟩
  calc
    _ ≤ ∑ _i : Fin d, (4*s)^2 := sum_le_sum (fun i _ => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2)
    _ = _ := by simp

def weight (u : Point d → ℝ) (r : ℕ) (a : Fin d → ℝ) (x : Point d) :=
  (u x)^2 * exp (-(16 * height u (2*r) / (r:ℝ)^2 * distanceSq x a))

theorem weight_nonneg (u : Point d → ℝ) (r : ℕ) (a : Fin d → ℝ) (x : Point d) :
    0 ≤ weight u r a x := by unfold weight; positivity

theorem weight_le {x : Point d} {a : Fin d → ℝ} (hx : x ∈ box d R) :
    weight u r a x ≤
      exp (2 * height u R - 16 * height u (2*r) / (r:ℝ)^2 * distanceSq x a) := by
  have hu : |u x| ≤ exp (height u R) := by
    rw [height,exp_log (zero_lt_one.trans_le (size_one _ _))]
    exact le_size hx
  rw [sub_eq_add_neg,exp_add,two_mul,exp_add, ← sq]
  exact mul_le_mul_of_nonneg_right (by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hu 2) (exp_pos _).le

def totalWeight (u : Point d → ℝ) (r : ℕ) (a : Fin d → ℝ) :=
  ∑ x ∈ box d (4*r), weight u r a x

theorem weight_close {x : Point d} {a : Fin d → ℝ} (hr : 0 < r) (hJ : 0 < J)
    (hB : 256*(d:ℝ) ≤ γ*J)
    (hx : distanceSq x a ≤ d*(4*(r/(J:ℝ)))^2) :
    16 * height u (2*r) / (r:ℝ)^2 * distanceSq x a ≤ γ * height u (2*r) / J := by
  have hu := height_nonneg u (2*r)
  calc
    _ ≤ 16 * height u (2*r) / (r:ℝ)^2 * (d*(4*(r/(J:ℝ)))^2) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = 256*d*(height u (2*r)/(J:ℝ)^2) := by field_simp;ring
    _ ≤ γ * J * (height u (2*r)/(J:ℝ)^2) := mul_le_mul_of_nonneg_right hB (by positivity)
    _ = _ := by field_simp

theorem total_lower {a : Fin d → ℝ} {x : Point d} {z : ℝ}
    (hx : x ∈ box d (4*r)) (he : |u x| = exp z)
    (hclose : 16 * height u (2*r) / (r:ℝ)^2 * distanceSq x a ≤ γ * height u (2*r) / J) :
    exp (2*z - γ * height u (2*r) / J) ≤ totalWeight u r a := by
  refine le_trans ?_ (single_le_sum (f:=weight u r a) (fun _ _ => weight_nonneg ..) hx)
  rw [weight,← sq_abs, he, sq, ← exp_add, ← exp_add, ← two_mul, ← sub_eq_add_neg]
  exact exp_le_exp.mpr (sub_le_sub_left hclose _)

theorem far_weight {x : Point d} {a : Fin d → ℝ} (hr : 0 < r) (ha : ∀ i, |a i| ≤ 2*r)
    (hb : height u (4*r) ≤ 4*height u (2*r))
    (hx : x ∈ box d (4*r)) (hx' : x ∉ box d (3*r)) :
    weight u r a x ≤ 1 := by
  have hu := height_nonneg u (2*r)
  refine (weight_le hx).trans (exp_le_one_iff.mpr ?_)
  have h := mul_le_mul_of_nonneg_left (distance_far ha hx')
    (show 0 ≤ 16 * height u (2*r) / (r:ℝ)^2 by positivity)
  rw [div_mul_cancel₀ _ (by positivity)] at h
  linarith

def outside (d r : ℕ) (t : ℝ) : Finset (Point d) :=
  (box d (4*r)).filter fun x => x ∈ box d ⌊t⌋₊ ∨ x ∉ box d (3*r)

private theorem exp_gap {x y z a : ℝ} (h : a ≤ z - x) (hy : 0 ≤ y) :
    2*x - y ≤ -a + (2*z-a) := by linarith

theorem outside_weight {a : Fin d → ℝ} {z : ℝ} (hr : 0 < r) (ha : ∀ i, |a i| ≤ 2*r)
    (hb : height u (4*r) ≤ 4*height u (2*r))
    (hZ : exp (2*z - γ * height u (2*r) / J) ≤ totalWeight u r a)
    (hgap : γ * height u (2*r) / J ≤ z - height u ⌊t⌋₊)
    {x : Point d} (hx : x ∈ outside d r t) :
    weight u r a x ≤ exp (-(γ * height u (2*r) / J)) * totalWeight u r a := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hZ (exp_pos _).le)
  rw [← exp_add]
  have h := height_nonneg u ⌊t⌋₊
  obtain ⟨hx,hx'|hx'⟩ := mem_filter.mp hx
  · have hnn : 0 ≤ 16 * height u (2*r) / (r:ℝ)^2 :=
      div_nonneg (mul_nonneg (by norm_num) (height_nonneg _ _)) (sq_nonneg _)
    exact (weight_le (u:=u) (r:=r) (a:=a) hx').trans (exp_le_exp.mpr
      (exp_gap hgap (mul_nonneg hnn (distance_nonneg x a))))
  · exact (far_weight hr ha hb hx hx').trans (one_le_exp ((show (0:ℝ) ≤ 2*height u ⌊t⌋₊ - 0 by rw [sub_zero];exact mul_nonneg (by norm_num) h).trans (exp_gap hgap le_rfl)))

theorem outside_upper {a : Fin d → ℝ} {E : ℝ}
    (hZ : 0 < totalWeight u r a)
    (hE : d * log (4*((2*r:ℕ):ℝ)+1) ≤ E/2)
    (hw : ∀ x ∈ outside d r t, weight u r a x ≤ exp (-E) * totalWeight u r a) :
    (∑ x ∈ outside d r t, weight u r a x / totalWeight u r a) ≤ exp (-(E/2)) := by
  have hc : ((outside d r t).card:ℝ) ≤ exp (E/2) := by
    refine (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans ?_
    rw [card_box]
    refine le_trans ?_ (exp_le_exp.mpr hE)
    rw [exp_nat_mul,exp_log (by positivity)]
    push_cast
    exact le_of_eq (by ring)
  refine (sum_le_sum (s:=outside d r t) (fun x hx => (div_le_iff₀ hZ).mpr (hw x hx))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

end CriticalLattice.Filtering.Window
