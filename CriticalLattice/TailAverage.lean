import CriticalLattice.TailDoubling

/-!
# A sparse-time extrapolation bound

For f of order r, the difference of f from any h-step average has
order at most r-1. The induction below charges a factor of three for
each block, so its exponential cost can be made arbitrarily small by
choosing a large fixed stride h.
-/

noncomputable section
namespace CriticalLattice.Tails
open Finset Real Translation
open scoped Classical

variable {d m n R B L : ℕ} {p q u : Point d → ℝ}

def den (d : ℕ) : ℝ := 1 + 2*d

lemma den_pos (d : ℕ) : 0 < den d := by unfold den; positivity

def avg (v : Point d → ℝ) (x : Point d) :=
  (v x + ∑ i, (v (x + axis i)+v (x - axis i))) / den d

lemma avg_op : (avg (d:=d)) = op shift (fun _ => (den d)⁻¹) univ := by
  funext f x
  simp [avg,op,Fintype.sum_option,Fintype.sum_sum_type,shift,←sum_add_distrib,
    div_eq_mul_inv,mul_comm,mul_add,mul_sum,sub_eq_add_neg]

lemma avg_add (f g : Point d → ℝ) (n : ℕ) :
    avg^[n] (f+g) = avg^[n] f + avg^[n] g := by
  rw [avg_op]
  exact iterate_add _ _ _ _ _ _

lemma avg_lap (f : Point d → ℝ) : avg f - f = (den d)⁻¹ • lap f := by
  funext x
  have := den_pos d
  simp only [avg,lap, op, Fintype.sum_option,Fintype.sum_sum_type,weight,shift,
    add_zero,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib, sub_eq_add_neg]
  field_simp
  unfold den
  ring

lemma lap_smul (a : ℝ) (f : Point d → ℝ) (n : ℕ) :
    lap^[n] (a • f) = a • lap^[n] f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext x
    simp only [lap,op,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun i _ => by ring

lemma drop_order (h : lap^[n+1] u = 0) (m : ℕ) :
    lap^[n] (avg^[m] u - u) = 0 := by
  induction m with
  | zero =>
    rw [Function.iterate_zero_apply,sub_self]
    exact Function.iterate_fixed (op_zero (shift (d:=d)) weight univ) n
  | succ m ih =>
    have hc : Function.Commute (lap (d:=d) (E:=ℝ)) avg := by
      rw [avg_op]
      exact op_comm _ _ _ _ _ _
    have hz : lap^[n+1] (avg^[m] u) = 0 := by
      rw [((hc.iterate_left (n+1)).iterate_right m) u,h,avg_op]
      exact Function.iterate_fixed (op_zero _ _ _) _
    rw [Function.iterate_succ_apply',show avg (avg^[m] u) - u =
      (avg (avg^[m] u) - avg^[m] u) + (avg^[m] u - u) by abel]
    rw [avg_lap]
    unfold lap at *
    rw [iterate_add,ih,add_zero]
    exact (lap_smul _ _ _).trans (by rw [Function.iterate_succ_apply] at hz;unfold lap;rw [hz,smul_zero])

lemma avg_window {a b : ℝ} (h : ∀ x ∈ box d (R+n), a ≤ u x ∧ u x ≤ b)
    (x : Point d) (hx : x ∈ box d R) : a ≤ avg^[n] u x ∧ avg^[n] u x ≤ b := by
  induction n generalizing R x with
  | zero => exact h _ hx
  | succ n ih =>
    have hall : ∀ y ∈ box d (R+1), a ≤ avg^[n] u y ∧ avg^[n] u y ≤ b := by
      apply ih
      rwa [show R+1+n = R+(n+1) by omega]
    have hi (i : Fin d) := hall _ (add_box hx (Walk.nil.step i).in_box)
    have hj (i : Fin d) := hall _ (add_box hx (Walk.nil.back i).in_box)
    simp only [zero_add,zero_sub,← sub_eq_add_neg] at hi hj
    have hc := hall _ (box_mono (by omega) hx)
    rw [Function.iterate_succ_apply',avg]
    constructor
    · rw [le_div_iff₀ (den_pos d)]
      have hh := sum_le_sum (s:=univ) fun i _ => add_le_add (hi i).1 (hj i).1
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
      unfold den
      linarith
    · rw [div_le_iff₀ (den_pos d)]
      have hh := sum_le_sum (s:=univ) fun i _ => add_le_add (hi i).2 (hj i).2
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
      unfold den
      linarith

lemma extrapolate {r h : ℕ} {H : ℝ} (hH : 0 ≤ H) (hu : lap^[r] u = 0)
    (hb : ∀ x ∈ box d (h*r), |u x| ≤ H) (hn : n ≤ h*m) :
    |avg^[n] u 0| ≤ 3^m * H := by
  induction m generalizing u H n r with
  | zero =>
    have hn' : n = 0 := by simpa using hn
    simpa only [hn',Function.iterate_zero_apply,pow_zero,one_mul] using hb 0 (by simp; intro i; positivity)
  | succ m ih =>
    cases r with
    | zero =>
      have he : u = 0 := hu
      rw [he,avg_op,Function.iterate_fixed (op_zero _ _ _),Pi.zero_apply,abs_zero]
      positivity
    | succ r =>
      let t := min h n
      have ht : t ≤ h := min_le_left _ _
      have hnt : n-t ≤ h*m := by unfold t;rw [mul_add,mul_one] at hn;omega
      have aux (x) (hx : x ∈ box d (h*r)) : |(avg^[t] u - u) x| ≤ 2*H := by
        have hwh : ∀ y ∈ box d (h*r+t), -H ≤ u y ∧ u y ≤ H :=
          fun y hy => abs_le.mp (hb _ (box_mono (by rw [mul_add,mul_one];omega) hy))
        have hc := abs_le.mpr (avg_window hwh x hx)
        have hw := hb x (box_mono (by rw [mul_add,mul_one];omega) hx)
        exact (abs_sub _ _).trans (by linarith)
      have he := ih (by positivity) (drop_order hu t) aux hnt
      have he' := ih hH hu hb hnt
      have iden : avg^[n] u = avg^[n-t] (avg^[t] u-u) + avg^[n-t] u := by
        rw [← avg_add,sub_add_cancel,← Function.iterate_add_apply,Nat.sub_add_cancel (min_le_right _ _)]
      rw [iden,Pi.add_apply,pow_succ]
      exact (abs_add_le _ _).trans (by linarith)

end CriticalLattice.Tails
