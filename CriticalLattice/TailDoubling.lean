import CriticalLattice.TailTransfer
import CriticalLattice.Little

/-!
# Dyadic propagation of a majority bound

There is no need to define a monotone median. A single starting box
and its successive doubles provide bounds at all intermediate radii.
-/

noncomputable section
namespace CriticalLattice.Tails
open Finset Real Translation
open scoped Classical

variable {d m n R B L : ℕ} {p q u : Point d → ℝ}

def Thin (u : Point d → ℝ) (s : ℕ) : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ∀ A : ℕ, ∃ N : ℕ, ∀ R ≥ N,
    A * (Below u R (exp (ξ*R))).card < R^s

lemma Above_mono {H T : ℝ} (hr : m ≤ n) (ht : T ≤ H) :
    Above u m H ⊆ Above u n T := by
  intro x hx
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨box_mono hr hx,ht.trans_lt hx'⟩

lemma Below_mono {H T : ℝ} (hr : m ≤ n) (ht : T ≤ H) :
    Below u m H ⊆ Below u n T := by
  intro x hx
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨box_mono hr hx,hx'.trans_le (neg_le_neg ht)⟩

lemma Thin.mono {s t : ℕ} (h : Thin u s) (hst : s ≤ t) : Thin u t := by
  intro ξ hξ A
  obtain ⟨N,hN⟩ := h ξ hξ A
  exact ⟨N+1,fun R hR => (hN R (by omega)).trans_le
    (Nat.pow_le_pow_right (by omega : 0 < R) hst)⟩

lemma thin_of_count (hd : 3 ≤ d) (hc : SmallExponentialLower u) : Thin u d := by
  intro ξ hξ A
  obtain ⟨C,N,hN⟩ := hc ξ hξ
  refine ⟨N+A*C+1,fun R hR => ?_⟩
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (hN R (by omega))) ?_
  rw [←mul_assoc]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega : A*C < R)
    (pow_pos (by omega : 0 < R) _)) (by rw [←pow_succ']; exact Nat.pow_le_pow_right (by omega) (K_lt hd))

lemma dyadic {r : ℕ} (hr : 0 < r) {S : ℕ} (hs : r ≤ S) :
    ∃ n : ℕ, r*2^n ≤ S ∧ S ≤ 2*(r*2^n) := by
  induction S,hs using Nat.le_induction with
  | base => exact ⟨0,by simp,by simp; omega⟩
  | succ i _ ih =>
    obtain ⟨n,hn,hi⟩ := ih
    by_cases h : i+1 ≤ 2*(r*2^n)
    · exact ⟨n,by omega,h⟩
    · refine ⟨n+1,?_,?_⟩ <;> rw [pow_succ,←mul_assoc r] <;> omega

lemma growing {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∃ N : ℕ, ∀ R ≥ N, C ≤ exp (a*R) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (C/a)
  refine ⟨N,fun R hR => ?_⟩
  have := (div_lt_iff₀ ha).mp (hN.trans_le (Nat.cast_le.mpr hR))
  linarith [add_one_le_exp (a*R)]

lemma Thin.base {a : ℝ} (h : Thin u d) (ha : 0 < a) (hL : 2 ≤ L) (P : ℕ) :
    ∃ N : ℕ, ∀ R ≥ N, 2*(P*(Below u (L*R) (exp (4*a*R))).card) ≤
      (box d (2*R)).card := by
  have hl : 0 < (L:ℝ) := by positivity
  obtain ⟨N,hN⟩ := h (4*a/L) (by positivity) (2*P*L^d)
  refine ⟨N,fun R hR => ?_⟩
  have ht := hN (L*R) (hR.trans (Nat.le_mul_of_pos_left _ (by omega)))
  rw [show 4*a/L*((L*R:ℕ):ℝ) = 4*a*R by push_cast;field_simp,mul_pow] at ht
  rw [card_box]
  refine (le_of_lt ?_).trans (Nat.pow_le_pow_left (by omega : R ≤ 2*(2*R)+1) _)
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (L^d))
  exact lt_of_eq_of_lt (by ring) ht

/-- Local quantitative transfer. L and P are chosen before the function. -/
theorem transfer (hs : Spread d) (ε : ℝ) (hε : 0 < ε) :
    ∃ L P : ℕ, 2 ≤ L ∧ ∀ u : Point d → ℝ, Harmonic u → Thin u d →
      ∃ N : ℕ, ∀ S ≥ N, (Above u S (exp (ε*S))).card ≤
        P*(Below u (L*S) (exp (ε/4*S))).card := by
  let a := ε/8
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨L,P,N,hL,hp⟩ := hs a ha
  refine ⟨L,P,hL,fun u hu ht => ?_⟩
  obtain ⟨A,hA⟩ := ht.base ha hL P
  obtain ⟨J,hJ⟩ := growing ha 2
  let r := N+A+J+1
  obtain ⟨z,_,hz⟩ := exists_max_image (box d r) (fun x => |u x|) ⟨0,by simp⟩
  let C := |u z| + 1
  have hc : 1 ≤ C := le_add_of_nonneg_left (abs_nonneg _)
  have hc' : 0 ≤ C := by linarith
  let H (R : ℕ) := C * exp (4*a*R)
  have hstep (R : ℕ) (hr : r ≤ R) :
      exp (a*R) * (H R + exp (4*a*R)) ≤ C * exp (6*a*R) := by
    have h₂ := hJ R (by unfold r at hr;omega)
    have h₁ : exp (4*a*R) ≤ H R := le_mul_of_one_le_left (exp_pos _).le hc
    refine (mul_le_mul_of_nonneg_left
      (show H R + exp (4*a*R) ≤ exp (a*R) * H R from
        (show H R + exp (4*a*R) ≤ 2 * H R by linarith).trans
          (mul_le_mul_of_nonneg_right h₂ ((exp_pos _).le.trans h₁))) (exp_pos _).le).trans_eq ?_
    rw [show 6*a*R = a*R+(a*R+4*a*R) by ring,exp_add,exp_add]
    unfold H
    ring
  have ih (n : ℕ) : 2*(Above u (r*2^n) (H (r*2^n))).card ≤ (box d (r*2^n)).card := by
    induction n with
    | zero =>
      rw [pow_zero,mul_one]
      have he : Above u r (H r) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hx,hh⟩ := mem_filter.mp hx
        exact hh.not_ge ((hz x hx).trans ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans
          (le_mul_of_one_le_right hc' (one_le_exp (by positivity)))))
      simp [he]
    | succ n ih =>
      let R := r*2^n
      have hr : r ≤ R := Nat.le_mul_of_pos_right _ (by positivity)
      have hH : 0 ≤ H R := mul_nonneg hc' (exp_pos _).le
      rw [pow_succ',mul_left_comm]
      have hh : exp (a*R)*(H R+exp (4*a*R)) ≤ H (2*R) := by
        refine (hstep R hr).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hc')
        push_cast
        nlinarith [mul_nonneg ha.le (Nat.cast_nonneg (α:=ℝ) R)]
      exact le_trans (Nat.mul_le_mul_left 2 ((card_le_card (Above_mono (le_refl _) hh)).trans
        (hp R (by unfold r at hr;omega) u hu _ _ hH (exp_pos _).le ih)))
          (hA R (by unfold r at hr;omega))
  obtain ⟨M,hM⟩ := growing (show 0 < 2*a by positivity) C
  refine ⟨r+M,fun S hS => ?_⟩
  obtain ⟨n,hn,hn'⟩ := dyadic (show 0 < r by unfold r; omega) (by omega : r ≤ S)
  let R := r*2^n
  have hr : r ≤ R := Nat.le_mul_of_pos_right _ (by positivity)
  have hlow : (R:ℝ) ≤ S := by exact_mod_cast hn
  have hhigh : (S:ℝ) ≤ 2*R := by exact_mod_cast hn'
  have hh : exp (a*R)*(H R+exp (4*a*R)) ≤ exp (ε*S) := by
    refine (hstep R hr).trans ((mul_le_mul_of_nonneg_right (hM S (by omega))
      (exp_pos _).le).trans ?_)
    rw [←exp_add,exp_le_exp]
    unfold a
    linarith [mul_le_mul_of_nonneg_left hlow hε.le]
  have hl : exp (ε/4*S) ≤ exp (4*a*R) := by
    rw [exp_le_exp]
    unfold a
    linarith [mul_le_mul_of_nonneg_left hhigh hε.le]
  exact (card_le_card (Above_mono hn' hh)).trans
    ((hp R (by unfold r at hr; omega) u hu _ _ (mul_nonneg hc' (exp_pos _).le)
      (exp_pos _).le (ih n)).trans (Nat.mul_le_mul_left P
        (card_le_card (Below_mono (Nat.mul_le_mul_left L hn) hl))))

theorem lower_tails (hd : 3 ≤ d) (h : SubsetControl d) : LowerTails d := by
  intro u hu hlow ε hε
  obtain ⟨L,P,hL,ht⟩ := transfer (spread h) ε hε
  obtain ⟨N,hN⟩ := ht u hu (thin_of_count hd hlow)
  have hl : 0 < (L:ℝ) := by positivity
  obtain ⟨C,M,hM⟩ := hlow (ε/4/L) (by positivity)
  refine ⟨P*(C*L^K d),M+N,fun R hR => ?_⟩
  have hc := hM (L*R) ((show M ≤ R by omega).trans (Nat.le_mul_of_pos_left _ (by omega)))
  change (Below u (L*R) (exp (ε/4/L*((L*R:ℕ):ℝ)))).card ≤ C * (L*R)^K d at hc
  rw [show ε/4/L*((L*R:ℕ):ℝ) = ε/4*R by push_cast;field_simp,mul_pow] at hc
  have hg := (hN R (by omega)).trans (Nat.mul_le_mul_left P hc)
  rw [mul_assoc,mul_assoc]
  simpa only [Above,Real.norm_eq_abs] using hg

theorem little_transfer {s : ℕ} (hd : s ≤ d) (h : SubsetControl d) (hu : Harmonic u)
    (hlo : Thin u s) (ε : ℝ) (hε : 0 < ε) (A : ℕ) :
    ∃ N : ℕ, ∀ R ≥ N, A * (Above u R (exp (ε*R))).card < R^s := by
  obtain ⟨L,P,hL,ht⟩ := transfer (spread h) ε hε
  obtain ⟨N,hN⟩ := ht u hu (hlo.mono hd)
  have hl : 0 < (L:ℝ) := by positivity
  obtain ⟨M,hM⟩ := hlo (ε/4/L) (by positivity) (L^s*A*P)
  refine ⟨M+N,fun R hR => ?_⟩
  have hc := hM (L*R) ((show M ≤ R by omega).trans (Nat.le_mul_of_pos_left _ (by omega)))
  rw [show ε/4/L*((L*R:ℕ):ℝ) = ε/4*R by push_cast;field_simp,mul_pow] at hc
  refine lt_of_le_of_lt (Nat.mul_le_mul_left A (hN R (by omega))) ?_
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (L^s))
  exact lt_of_eq_of_lt (by ring) hc

theorem little_zero (hd : 3 ≤ d) (h : SubsetControl d) (hsep : Filtering.Separated d)
    (hu : Harmonic u) (hlo : Thin u (K d)) : ZeroType u := by
  refine Filtering.little_zero hsep hu (fun ε hε A => ?_)
  simpa only [largeSites, Above, Real.norm_eq_abs] using
    little_transfer (K_lt hd).le h hu hlo ε hε A

end CriticalLattice.Tails
