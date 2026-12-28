import CriticalLattice.WindowEnergy

/-!
# Flux across sparse annuli

Only boundary terms survive summing the discrete Laplacian of the square.
A sparse thick shell therefore forces the total quadratic flux to double.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace CriticalLattice.Filtering.Window
variable {d : ℕ} {v : Point d → ℝ} {n h L r R : ℕ}


def outgoing (B : Finset (Point d)) (v : Point d → ℝ) (x z : Point d) : ℝ :=
  if x+z ∈ B then 0 else v (x+z)^2-v x^2

def edges (B : Finset (Point d)) (v : Point d → ℝ) (x : Point d) : ℝ :=
  ∑ i, (outgoing B v x (axis i) + outgoing B v x (-axis i))

private theorem cancel (B : Finset (Point d)) (v : Point d → ℝ) (z : Point d) :
    ∑ x ∈ B, ((v (x+z)^2-v x^2) + (v (x-z)^2-v x^2)) =
      ∑ x ∈ B, (outgoing B v x z + outgoing B v x (-z)) := by
  have h : (∑ x ∈ B, if x+z ∈ B then v (x+z)^2-v x^2 else 0) =
      ∑ x ∈ B, if x-z ∈ B then v x^2-v (x-z)^2 else 0 := by
    rw [← sum_filter,← sum_filter]
    apply sum_bij' (fun x _ => x+z) (fun x _ => x-z)
    · simp [and_comm]
    · simp [and_comm]
    · simp
    · simp
    · simp
  have h₁ : ∑ x ∈ B, (v (x+z)^2-v x^2) = (∑ x ∈ B, outgoing B v x z) +
      ∑ x ∈ B, if x+z ∈ B then v (x+z)^2-v x^2 else 0 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by unfold outgoing;split <;> simp
  have h₂ : ∑ x ∈ B, (v (x-z)^2-v x^2) = (∑ x ∈ B, outgoing B v x (-z)) -
      ∑ x ∈ B, if x-z ∈ B then v x^2-v (x-z)^2 else 0 := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by unfold outgoing;rw [← sub_eq_add_neg];split <;> simp
  rw [sum_add_distrib,sum_add_distrib,h₁,h₂,h]
  ring

theorem flow_boundary (v : Point d → ℝ) (r : ℕ) :
    flow v (r+1) = ∑ x ∈ shell d r (r+1), edges (box d (r+1)) v x := by
  have he : flow v (r+1) = ∑ x ∈ box d (r+1), edges (box d (r+1)) v x := by
    unfold flow flux edges
    rw [sum_comm,sum_comm (s:=box d (r+1))]
    exact sum_congr rfl fun i _ => cancel _ _ _
  rw [he]
  symm
  refine sum_subset (show shell d r (r+1) ⊆ box d (r+1) from sdiff_subset) ?_
  intro x hx hn
  have hx' : x ∈ box d r := by
    by_contra h
    exact hn (mem_sdiff.mpr ⟨hx,h⟩)
  apply sum_eq_zero
  intro i _
  have ha : axis i ∈ box d 1 := by simpa using (Walk.nil.step i).in_box
  have hb : -axis i ∈ box d 1 := by simpa using (Walk.nil.back i).in_box
  simp only [outgoing,if_pos (add_box hx' ha),if_pos (add_box hx' hb), add_zero]

private theorem outgoing_bound (B : Finset (Point d)) (v : Point d → ℝ) (x z : Point d)
    {t : ℝ} (ht : 1 ≤ t) :
    t * outgoing B v x z ≤ 2*t^2*(v (x+z)-v x)^2 + v x^2 := by
  unfold outgoing
  split
  · rw [mul_zero];positivity
  · have h : t ≤ t^2 := by nlinarith
    have he := mul_le_mul_of_nonneg_right h (sq_nonneg (v (x+z) - v x))
    nlinarith only [he,sq_nonneg (t*(v (x+z)-v x)-v x)]

theorem edge_bound (B : Finset (Point d)) (v : Point d → ℝ) (x : Point d)
    {t : ℝ} (ht : 1 ≤ t) :
    t * edges B v x ≤ 2*t^2*grad v x + 2*d*v x^2 := by
  have he : 2*d*v x^2 = ∑ _i : Fin d, 2*v x^2 := by simp; ring
  unfold edges grad
  rw [he,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h := outgoing_bound B v x (axis i) ht
  have h' := outgoing_bound B v x (-axis i) ht
  rw [← sub_eq_add_neg] at h'
  linarith only [h,h']

theorem flow_step (hv : Subsolution v) {t : ℝ} (ht : 1 ≤ t) (r : ℕ) :
    t * flow v (r+1) ≤ 2*t^2 * (flow v (r+1) - flow v r) +
      2*d*mass v (shell d r (r+1)) := by
  have he : flow v (r+1) - flow v r = ∑ x ∈ shell d r (r+1), flux v x :=
    (sum_sdiff_eq_sub (box_mono (Nat.le_succ r))).symm
  rw [he,flow_boundary v r,mass,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun x _ => (edge_bound _ v x ht).trans (add_le_add
    (mul_le_mul_of_nonneg_left (hv.le_flux x) (by positivity)) le_rfl)

theorem flow_band (hv : Subsolution v) {t : ℝ} (ht : 1 ≤ t) (r L : ℕ) :
    L*t * flow v r ≤ 2*t^2 * (flow v (r+L) - flow v r) +
      2*d*mass v (shell d r (r+L)) := by
  induction L with
  | zero => simp [mass,shell]
  | succ L ih =>
    have ht' := flow_step hv ht (r+L)
    have he : mass v (shell d r (r+(L+1))) = mass v (shell d r (r+L)) +
        mass v (shell d (r+L) (r+L+1)) := by
      unfold mass shell
      rw [← Nat.add_assoc,sum_sdiff_eq_sub (box_mono (show r ≤ r+L+1 by omega)),
        sum_sdiff_eq_sub (box_mono (Nat.le_add_right r L)),
        sum_sdiff_eq_sub (box_mono (Nat.le_succ (r+L)))]
      ring
    rw [he,← Nat.add_assoc,Nat.cast_succ]
    linarith only [ht', ih, mul_le_mul_of_nonneg_left (hv.mono (show r ≤ r+L+1 by omega))
      (show 0 ≤ t by linarith)]

def width (d : ℕ) := 4 + 8*d^3

def stride (d : ℕ) := 1 + width d + d

def count (v : Point d → ℝ) (r : ℕ) := ((box d r).filter (fun x => v x ≠ 0)).card

theorem Subsolution.flow_nonneg (hv : Subsolution v) (r : ℕ) : 0 ≤ flow v r :=
  sum_nonneg fun _ _ => hv.flux_nonneg _

theorem count_mono (v : Point d → ℝ) (hr : r ≤ R) : count v r ≤ count v R :=
  card_le_card (filter_subset_filter _ (box_mono hr))

theorem double (hd : 0 < d) (hv : Subsolution v) (hh : 0 < h) (r : ℕ)
    (hc : 2 * (count v (r+stride d*h) - count v r) ≤ h^d) :
    2 * flow v r ≤ flow v (r+stride d*h) := by
  let L := width d*h
  let R := r+stride d*h
  have he : r+h+L+d*h = R := by unfold R L stride; ring
  let T := ((box d R).filter (fun x => v x ≠ 0)) \ ((box d r).filter (fun x => v x ≠ 0))
  have ht : 2*T.card ≤ (box d h).card := by
    unfold T
    rw [card_sdiff_of_subset (filter_subset_filter _ (box_mono (by omega : r ≤ R))),card_box]
    exact hc.trans (Nat.pow_le_pow_left (by omega) _)
  have hs : mass v (shell d (r+h) (r+h+L)) ≤ 2 * ((d*h:ℕ):ℝ)^2 * flow v R := by
    refine sparse_mass hv _ T (r:=r+h+L) sdiff_subset he.le ?_ ht
    intro x hx z hz hn
    obtain ⟨hx,hout⟩ := mem_sdiff.mp hx
    have hz' : -z ∈ box d h := by
      rw [mem_box]
      intro j
      have hj := mem_box.mp hz j
      rw [Pi.neg_apply]
      omega
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨?_,hn⟩,?_⟩
    · have hd' : h ≤ d*h := Nat.le_mul_of_pos_left h hd
      exact box_mono (by omega) (add_box hx hz)
    · intro h
      have := add_box (mem_filter.mp h).1 hz'
      rw [add_neg_cancel_right] at this
      exact hout this
  have hB := flow_band hv (show (1:ℝ) ≤ h by exact_mod_cast hh) (r+h) L
  have hmono : flow v (r+h+L) - flow v (r+h) ≤ flow v R :=
    (sub_le_self _ (hv.flow_nonneg _)).trans (hv.mono (by omega))
  have H : ((width d : ℝ) * h) * h * flow v r ≤
      2*(h:ℝ)^2*flow v R + 2*d*(2*((d*h:ℕ):ℝ)^2*flow v R) := by
    have hL : (L:ℝ) = width d * (h:ℝ) := by simp [L]
    rw [← hL]
    refine le_trans (mul_le_mul_of_nonneg_left (hv.mono (Nat.le_add_right r h))
      (by positivity : 0 ≤ (L:ℝ)*h)) ?_
    exact hB.trans (add_le_add (mul_le_mul_of_nonneg_left hmono (by positivity))
      (mul_le_mul_of_nonneg_left hs (by positivity)))
  unfold width at H
  push_cast at H
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (2+4*(d:ℝ)^3)*(h:ℝ)^2)).mp
  linarith only [H]

theorem iterate (hd : 0 < d) (hv : Subsolution v) (hh : 0 < h) (r n : ℕ) :
    ∃ g : ℕ, n*h^d ≤ 2 * count v (r+n*(stride d*h)) + g*h^d ∧
      2^g * flow v r ≤ flow v (r+n*(stride d*h)) := by
  induction n with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨g,hg,hf⟩ := ih
    let R := r+n*(stride d*h)
    simp only [Nat.succ_mul n,← Nat.add_assoc]
    change ∃ k, n*h^d+h^d ≤ 2 * count v (R+stride d*h) + k*h^d ∧
      2^k * flow v r ≤ flow v (R+stride d*h)
    have hm := count_mono v (Nat.le_add_right R (stride d*h))
    by_cases hc : 2 * (count v (R+stride d*h) - count v R) ≤ h^d
    · refine ⟨g+1,?_,?_⟩
      · rw [Nat.succ_mul g]
        unfold R at *
        omega
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 2)).trans
        (double hd hv hh R hc)
    · refine ⟨g,?_,hf.trans (hv.mono (Nat.le_add_right R _))⟩
      unfold R at *
      omega

theorem many_doublings (hd : 0 < d) (hv : Subsolution v) (hh : 0 < h)
    (hr : r+2*n*(stride d*h) ≤ R) (hc : 2*count v R ≤ n*h^d) :
    2^n * flow v r ≤ flow v R := by
  obtain ⟨g,hg,hf⟩ := iterate hd hv hh r (2*n)
  have ht : n ≤ g := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < h^d)
    have := count_mono v hr
    rw [mul_assoc] at hg
    omega
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht)
    (hv.flow_nonneg _)).trans (hf.trans (hv.mono hr))

end CriticalLattice.Filtering.Window
