import CriticalLattice.TailTilt

/-!
# Propagation of a bound on a small cube

The time J R and the final d m steps are chosen so that the accumulated
costs are at most exp (ε R). This avoids any kernel asymptotics.
-/

noncomputable section
namespace CriticalLattice.Tails
open Finset Real Translation
open scoped Classical

variable {d m n R B L : ℕ} {p q u : Point d → ℝ}


lemma avg_local (he : ∀ x ∈ box d n, p x = q x) :
    avg^[n] p 0 = avg^[n] q 0 := by
  have h : ∀ x ∈ box d (0+n), (0:ℝ) ≤ (p-q) x ∧ (p-q) x ≤ 0 := by
    rw [zero_add]
    intro x hx
    simp [he _ hx]
  have h' := avg_window h 0 (by simp)
  have h'' := le_antisymm h'.2 h'.1
  have hi := congrFun (avg_add (p-q) q n) 0
  rwa [sub_add_cancel,Pi.add_apply,h'',zero_add] at hi

lemma lap_tr (u : Point d → ℝ) (y : Point d) (r : ℕ) :
    lap^[r] (fun x => u (x+y)) = fun x => lap^[r] u (x+y) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext x
    simp only [lap,op,add_right_comm x y]

lemma walk_cost (hd : 0 < m) {a ε : ℝ} (hm : (m:ℝ) ≤ a*R)
    (he : (12*d + den d*d + 3)*a ≤ ε) :
    2*exp (2*(d*(a*((6*R:ℕ):ℝ))))*den d^(d*m)*3^m ≤ exp (ε*R) := by
  have hp := den_pos d
  have h1 : (2:ℝ) ≤ exp (a*R) := by
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hd
    linarith [add_one_le_exp (a*R)]
  have h2 : den d^(d*m) ≤ exp (den d)^(d*m) :=
    pow_le_pow_left₀ hp.le (by linarith [add_one_le_exp (den d)]) _
  have h3 : (3:ℝ)^m ≤ exp 2^m :=
    pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 2]) _
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right h1 (exp_pos _).le)
    h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,← exp_add,exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg R),
    mul_le_mul_of_nonneg_left hm (show 0 ≤ den d*d by positivity),hm]

lemma block_size {J K : ℕ} (_hJ : 1 ≤ J) (hK : 1 ≤ K)
    (hR : K*(4*J*K+1) ≤ R) {a : ℝ} (ha : 0 ≤ a) (hk : 1 ≤ (K:ℝ)*a) :
    ∃ m : ℕ, 0 < m ∧ m ≤ R ∧ (m:ℝ) ≤ a*R ∧ 2*(J*R) ≤ m^2 ∧
      J*R+d*m ≤ ((J+d)*(2*K))*m := by
  let m := R/K
  have h1 : 4*J*K+1 ≤ m := (Nat.le_div_iff_mul_le hK).mpr (by rwa [mul_comm])
  have h2 : m*K ≤ R := Nat.div_mul_le_self _ _
  have h3 : R ≤ 2*K*m := by
    have h4 : R < (m+1)*K := lt_of_not_ge fun h =>
      (Nat.not_succ_le_self m) ((Nat.le_div_iff_mul_le hK).mpr h)
    nlinarith [Nat.le_mul_of_pos_left K (by omega : 0 < m)]
  have hm : m ≤ R := (Nat.le_mul_of_pos_right _ hK).trans h2
  refine ⟨m,by omega,hm,?_,?_,?_⟩
  · have h2' : (m:ℝ)*K ≤ R := by exact_mod_cast h2
    linarith only [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_left h2' ha]
  · rw [pow_two]
    nlinarith only [Nat.mul_le_mul_left (2*J) h3,Nat.mul_le_mul_right m h1,
      Nat.zero_le m]
  · nlinarith only [Nat.mul_le_mul_left (J+d) h3,Nat.mul_le_mul_left d hm]

theorem propagate {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    ∃ L h N : ℕ, 5 ≤ L ∧ ∀ R ≥ N, ∀ r : ℕ,
      ∀ u : Point d → ℝ, lap^[r] u = 0 →
      (∀ x ∈ box d (L*R), 0 ≤ u x) →
      ∀ H : ℝ, 0 ≤ H → ∀ y ∈ box d (2*R), (∀ x ∈ box d (h*r), |u (x+y)| ≤ H) →
      ∀ z ∈ box d (4*R), u z ≤ exp (ε*R)*H := by
  let C : ℝ := 12*d + den d*d + 3
  have hp := den_pos d
  have hc : 0 < C := by unfold C; positivity
  let a := min 1 (ε/C)
  have ha : 0 < a := by unfold a; positivity
  have he : C*a ≤ ε := by rw [mul_comm];exact (le_div_iff₀ hc).mp (min_le_right _ _)
  obtain ⟨J,hJ⟩ := exists_nat_gt (6*den d/2/a)
  obtain ⟨K,hK⟩ := exists_nat_gt (1/a)
  have hj : 0 < J := by exact_mod_cast lt_trans (by positivity : (0:ℝ) < _) hJ
  have hk : 0 < K := by exact_mod_cast lt_trans (by positivity : (0:ℝ) < _) hK
  let L := J+d+5
  let h := (J+d)*(2*K)
  refine ⟨L,h,K*(4*J*K+1),by unfold L;omega,fun R hR r u hu hpos H hH y hy hc' z hz => ?_⟩
  obtain ⟨m,hm,hm',hm'',h1,h2⟩ := block_size (d:=d) hj hk hR ha.le ((div_lt_iff₀ ha).mp hK).le
  let n := J*R
  let f (x : Point d) := u (x+y)
  let g (x : Point d) := max (f x) 0
  have hz' : z-y ∈ box d (6*R) := by
    rw [mem_box]
    intro i
    have := mem_box.mp hz i
    have := mem_box.mp hy i
    rw [Pi.sub_apply]
    omega
  let v (i : Fin d) : ℝ := ((z-y) i:ℝ)/n
  have hn : 0 < n := Nat.mul_pos hj (hm.trans_le hm')
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hv (i : Fin d) : |den d / 2 * v i| ≤ a := by
    unfold v
    rw [←mul_div_assoc,abs_div,abs_of_pos hn',div_le_iff₀ hn',abs_mul,
      abs_of_pos (show 0 < den d / 2 by positivity)]
    have ht : |((z-y) i:ℝ)| ≤ ((6*R:ℕ):ℝ) := by
      exact_mod_cast abs_le.mpr (mem_box.mp hz' i)
    refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
    unfold n
    push_cast
    linarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ ha).mp hJ).le (Nat.cast_nonneg R)]
  have hnz (i : Fin d) : (n:ℝ) * v i = (z-y) i := by unfold v;field_simp
  have hl : u z ≤ g (z-y) := by unfold g f;rw [sub_add_cancel];exact le_max_left _ _
  have ht := walk_point (fun x => show 0 ≤ g x from le_max_right _ _) hz' hn
    h1 (by omega) ha.le (min_le_left _ _) hv hnz
  have hl' : n+d*m+2*R ≤ L*R := by
    unfold n L
    nlinarith [Nat.mul_le_mul_left d hm']
  have hid : avg^[n+d*m] g 0 = avg^[n+d*m] f 0 := by
    apply avg_local
    exact fun x hx => max_eq_left (hpos _ (box_mono hl' (add_box hx hy)))
  rw [hid] at ht
  have hu' : lap^[r] f = 0 := by unfold f;rw [lap_tr,hu];rfl
  have hmax := extrapolate (n:=n+d*m) (m:=m) (h:=h) hH hu' hc' h2
  refine (hl.trans ht).trans ((mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans hmax) (by positivity)).trans ?_)
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (walk_cost hm hm'' he) hH

/-- A local Remez estimate with an exponentially small remainder. The
output cube is allowed to have any fixed positive relative size. -/
def WeakRemez (d : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ b : ℝ, 0 < b ∧ ∃ J N : ℕ, 1 ≤ J ∧
    ∀ R ≥ N, ∀ r : ℕ, 1 ≤ r → J*r ≤ R →
      ∀ u : Point d → ℝ, lap^[r] u = 0 →
      ∀ H M : ℝ, 0 ≤ H → 0 ≤ M →
      2*((box d R).filter fun x => H < |u x|).card ≤ (box d R).card →
      (∀ x ∈ box d (4*R), |u x| ≤ M) →
      ∃ y ∈ box d (2*R), ∀ x ∈ box d (R/J),
        |u (x+y)| ≤ exp (a*R)*H + exp (-b*R)*M

lemma absorb {a b c M H : ℝ} (hca : c ≤ a/4) (hcb : c ≤ b/4)
    (ha : 2 ≤ exp (a/4*R)) (hb : 2 ≤ exp (b/4*R))
    (hM : 0 ≤ M) (hH : 0 ≤ H)
    (h : M ≤ exp (c*R)*(exp (a/4*R)*H + exp (-b*R)*M)) :
    M ≤ exp (a*R)*H := by
  have hnr : (0:ℝ) ≤ R := Nat.cast_nonneg _
  have hab : 0 ≤ a/4*R := le_of_not_gt fun h =>
    (exp_lt_one_iff.mpr h).not_ge (by linarith)
  have hbb : 0 ≤ b/4*R := le_of_not_gt fun h =>
    (exp_lt_one_iff.mpr h).not_ge (by linarith)
  have h1 : 2*(exp (c*R)*exp (a/4*R)) ≤ exp (a*R) := by
    refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
    rw [←exp_add,←exp_add,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hca hnr]
  have h2 : 2*(exp (c*R)*exp (-b*R)) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
    rw [←exp_add,←exp_add,exp_le_one_iff]
    linarith [mul_le_mul_of_nonneg_right hcb hnr]
  linarith only [h,mul_le_mul_of_nonneg_right h1 hH,mul_le_mul_of_nonneg_right h2 hM]

theorem subset_of_weak (h : WeakRemez d) : SubsetControl d := by
  intro a ha
  obtain ⟨b,hb,J,N,hJ,hrem⟩ := h (a/4) (by positivity)
  let c := min (a/4) (b/4)
  obtain ⟨L,t,Q,hL,hprop⟩ := propagate (ε:=c) (by unfold c; positivity) d
  obtain ⟨A,hA⟩ := growing (a:=a/4) (by positivity) 2
  obtain ⟨B,hB⟩ := growing (a:=b/4) (by positivity) 2
  refine ⟨L,J+t*J,N+Q+A+B,by omega,by omega,fun R hR r hr hr' u hu hp H hH hh => ?_⟩
  rw [add_mul] at hr'
  have h4 (x) (hx : x ∈ box d (4*R)) : 0 ≤ u x :=
    hp _ (box_mono (Nat.mul_le_mul_right _ (by omega)) hx)
  obtain ⟨z,hz,hmax⟩ := exists_max_image (box d (4*R)) u
    ⟨0,by simp⟩
  have hn := h4 z hz
  have hhi : 2*((box d R).filter fun x => H < |u x|).card ≤ (box d R).card := by
    refine le_trans (Nat.mul_le_mul_left 2 (card_le_card ?_)) hh
    intro x hx
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    rw [abs_of_nonneg (h4 x (box_mono (by omega) hx))] at ht
    exact mem_filter.mpr ⟨hx,ht⟩
  obtain ⟨y,hy,hx⟩ := hrem R (by omega) r hr (by omega) u hu H (u z) hH hn hhi
    (fun x hx => by rw [abs_of_nonneg (h4 x hx)];exact hmax _ hx)
  have ht : t*r ≤ R/J := (Nat.le_div_iff_mul_le hJ).mpr (by
    rw [mul_right_comm]; omega)
  have hbound := hprop R (by omega) r u hu hp (exp (a/4*R)*H + exp (-b*R)*u z) (by positivity) y hy
    (fun x h => hx _ (box_mono ht h)) z hz
  intro x hx'
  exact (hmax x (box_mono (by omega) hx')).trans
    (absorb (min_le_left _ _) (min_le_right _ _) (hA R (by omega)) (hB R (by omega))
      hn hH hbound)

theorem lower_of_weak (hd : 3 ≤ d) (h : WeakRemez d) : LowerTails d :=
  lower_tails hd (subset_of_weak h)


end CriticalLattice.Tails
