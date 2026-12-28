import CriticalLattice.TailAverage

/-!
# A polynomial cost for fixed drift after an exponential tilt

The linear subsolution 1+t ≤ exp(t) introduces a drift. A quadratic
penalty then follows the characteristic at speed v. This provides
pointwise propagation on the original lattice without a Fourier kernel.
-/

noncomputable section
namespace CriticalLattice.Tails
open Finset Real Translation
open scoped Classical

variable {d m n R B L : ℕ} {p q u : Point d → ℝ}

def phase (v : Fin d → ℝ) (z x : Point d) :=
  ∑ i, den d / 2 * v i * ((x i:ℝ) - z i)

def dist (v : Fin d → ℝ) (z x : Point d) (n : ℕ) :=
  ∑ i, ((x i:ℝ) - z i + n * v i)^2

variable {v : Fin d → ℝ} {z x : Point d}

lemma step_plus (x z : Point d) (v : Fin d → ℝ) (n : ℕ) (i : Fin d) :
    phase v z (x+axis i) = phase v z x + den d / 2 * v i ∧
    dist v z (x+axis i) n = dist v z x n + (2*((x i:ℝ) - z i + n*v i)+1) := by
  constructor <;> simp only [phase,dist] <;>
    rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ _ (mem_univ i)] <;>
    rw [add_assoc] <;> apply congrArg₂ (·+·)
  all_goals
    first
    | apply sum_congr rfl; intro j hj
      simp [axis,(mem_erase.mp hj).1]
    | simp [axis]; ring

lemma step_minus (x z : Point d) (v : Fin d → ℝ) (n : ℕ) (i : Fin d) :
    phase v z (x-axis i) = phase v z x + -(den d / 2 * v i) ∧
    dist v z (x-axis i) n = dist v z x n + (-2*((x i:ℝ) - z i + n*v i)+1) := by
  constructor <;> simp only [phase,dist] <;>
    rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ _ (mem_univ i)] <;>
    rw [add_assoc] <;> apply congrArg₂ (·+·)
  all_goals
    first
    | apply sum_congr rfl; intro j hj
      simp [axis,(mem_erase.mp hj).1]
    | simp [axis]; ring

lemma tangent {a b w : ℝ} (ha : 0 ≤ 1 + a) (hw : 0 ≤ w) (h : exp a * b ≤ w) :
    (1+a)*b ≤ w := by
  rcases le_total 0 b with hb|hb
  · exact (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp a]) hb).trans h
  · exact (mul_nonpos_of_nonneg_of_nonpos ha hb).trans hw

lemma drift_step (v : Fin d → ℝ) (z x : Point d) (n : ℕ) (T : ℝ) :
    den d * (T - (n+1:ℕ) - dist v z x (n+1)) ≤
      T - n - dist v z x n + ∑ i,
      ((1+den d / 2 * v i) * (T - n - dist v z (x+axis i) n)
        + (1+ -(den d / 2 * v i)) * (T - n - dist v z (x-axis i) n)) := by
  let Y := T - n - dist v z x n
  let b (i : Fin d) := 2*((x i:ℝ)-z i+n*v i) * v i + (v i)^2
  have he : dist v z x (n+1) = dist v z x n + ∑ i, b i := by
    unfold dist b
    rw [←sum_add_distrib]
    exact sum_congr rfl fun i _ => by push_cast; ring
  have hf (i : Fin d) :
      2*Y - 2 - den d * b i ≤
      (1+den d / 2 * v i) * (T - n - dist v z (x+axis i) n)
        + (1+ -(den d / 2 * v i)) * (T - n - dist v z (x-axis i) n) := by
    rw [(step_plus x z v n i).2,(step_minus x z v n i).2]
    unfold Y b
    linarith only [mul_nonneg (den_pos d).le (sq_nonneg (v i))]
  refine le_trans ?_ (add_le_add (le_refl _) (sum_le_sum (s:=univ) (fun i _ => hf i)))
  rw [he,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
  unfold Y
  rw [Nat.cast_add,Nat.cast_one]
  unfold den
  linarith

lemma avg_nonneg (hu : ∀ x, 0 ≤ u x) (n : ℕ) (x : Point d) : 0 ≤ avg^[n] u x := by
  induction n generalizing x with
  | zero => exact hu x
  | succ n ih =>
    rw [Function.iterate_succ_apply',avg]
    exact div_nonneg (add_nonneg (ih _) (sum_nonneg fun _ _ =>
      add_nonneg (ih _) (ih _))) (den_pos _).le

lemma heat {T C : ℝ} (hc : 0 ≤ C) (hu : ∀ x, 0 ≤ u x)
    (hv : ∀ i, |den d / 2 * v i| ≤ 1)
    (h : ∀ x, exp (phase v z x) * C * (T - dist v z x 0) ≤ u x)
    (n : ℕ) (x : Point d) :
    exp (phase v z x) * C * (T - n - dist v z x n) ≤ avg^[n] u x := by
  induction n generalizing x with
  | zero => simpa using h x
  | succ n ih =>
    rw [Function.iterate_succ_apply',avg,le_div_iff₀ (den_pos d),mul_assoc (exp _ * C),mul_comm _ (den d)]
    refine le_trans (mul_le_mul_of_nonneg_left (drift_step v z x n T)
      (mul_nonneg (exp_pos _).le hc)) ?_
    rw [mul_add,mul_sum]
    refine add_le_add (ih x) (sum_le_sum fun i _ => ?_)
    rw [mul_add]
    have ha := abs_le.mp (hv i)
    have h₁ := ih (x+axis i)
    have h₂ := ih (x-axis i)
    rw [(step_plus x z v n i).1,exp_add] at h₁
    rw [(step_minus x z v n i).1,exp_add] at h₂
    apply add_le_add
    · rw [←mul_assoc,mul_comm _ (1+_ ),mul_assoc]
      apply tangent (by linarith) (avg_nonneg hu _ _)
      exact (le_of_eq (by ring)).trans h₁
    · rw [←mul_assoc,mul_comm _ (1+_),mul_assoc]
      apply tangent (by linarith) (avg_nonneg hu _ _)
      exact (le_of_eq (by ring)).trans h₂

lemma short_walk {z : Point d} (hz : z ∈ box d B) : Walk (d*B) z := by
  have h1 (i : Fin d) (a : ℤ) : Walk a.natAbs (Pi.single i a : Point d) := by
    induction a using Int.induction_on with
    | zero => simpa using (Walk.nil (d:=d))
    | succ n ih =>
      rw [show ((n:ℤ)+1).natAbs = (n:ℤ).natAbs+1 by omega]
      simpa [axis,Pi.single_add] using ih.step i
    | pred n ih =>
      rw [show (-(n:ℤ)-1).natAbs = (-(n:ℤ)).natAbs+1 by omega]
      simpa [axis,Pi.single_sub] using ih.back i
  have h2 (s : Finset (Fin d)) : Walk (s.card*B) (∑ i ∈ s, Pi.single i (z i) : Point d) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Walk.nil (d:=d))
    | @insert i s hi ih =>
      rw [card_insert_of_notMem hi,add_mul,one_mul,add_comm _ B,sum_insert hi]
      exact ((h1 i (z i)).mono (by have := mem_box.mp hz i; omega : (z i).natAbs ≤ B)).concat ih
  have he : (∑ i, Pi.single i (z i) : Point d) = z := by
    funext i; rw [Finset.sum_apply]; exact Fintype.sum_pi_single i z
  simpa only [he,card_univ,Fintype.card_fin] using h2 univ

lemma walk_heat (hu : ∀ x, 0 ≤ u x) {w : Point d} (hw : Walk n w) (x : Point d) :
    u (x+w) ≤ den d ^ n * avg^[n] u x := by
  have hs (m : ℕ) (x : Point d) (y : Point d)
      (hy : y = x ∨ ∃ i, y = x+axis i ∨ y = x-axis i) :
      avg^[m] u y ≤ den d * avg^[m+1] u x := by
    rw [Function.iterate_succ_apply',avg,mul_div_cancel₀ _ (den_pos _).ne']
    have hp := avg_nonneg hu m
    have hh (i : Fin d) := add_nonneg (hp (x+axis i)) (hp (x-axis i))
    rcases hy with rfl|⟨i,h⟩
    · exact le_add_of_nonneg_right (sum_nonneg fun i _ => hh i)
    refine le_trans ?_ (le_add_of_nonneg_left (hp x))
    refine le_trans ?_ (single_le_sum (s:=univ) (fun j _ => hh j) (mem_univ i))
    rcases h with rfl|rfl
    · exact le_add_of_nonneg_right (hp _)
    · exact le_add_of_nonneg_left (hp _)
  induction hw generalizing x with
  | nil => simp
  | @step m w _ i ih =>
    rw [add_comm w,← add_assoc,pow_succ,mul_assoc]
    exact (ih _).trans (mul_le_mul_of_nonneg_left
      (hs _ _ _ (.inr ⟨i,.inl rfl⟩)) (pow_nonneg (den_pos _).le _))
  | @back m w _ i ih =>
    rw [sub_eq_add_neg,add_comm w,←add_assoc,← sub_eq_add_neg,pow_succ,mul_assoc]
    exact (ih _).trans (mul_le_mul_of_nonneg_left
      (hs _ _ _ (.inr ⟨i,.inr rfl⟩)) (pow_nonneg (den_pos _).le _))
  | @wait m w _ ih =>
    rw [pow_succ,mul_assoc]
    exact (ih _).trans (mul_le_mul_of_nonneg_left
      (hs _ _ _ (.inl rfl)) (pow_nonneg (den_pos _).le _))

lemma phase_bound {a : ℝ} (ha : 0 ≤ a) (hv : ∀ i, |den d / 2 * v i| ≤ a)
    (hx : z-x ∈ box d B) : |phase v z x| ≤ d*(a*B) := by
  unfold phase
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh := mem_box.mp hx
  have h (i : Fin d) : |(x i:ℝ)-z i| ≤ B := by
    exact_mod_cast (show |x i-z i| ≤ (B:ℤ) by
      have := hh i;rw [Pi.sub_apply] at this;rw [abs_le];omega)
  refine le_trans (b:=∑ _ : Fin d, a*B) ?_ (by simp)
  exact sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul (hv i) (h i) (abs_nonneg _) ha

lemma close_of_dist (hv : dist v z x 0 < (B:ℝ)^2) : z-x ∈ box d B := by
  rw [mem_box]
  intro i
  have hh : ((x i:ℝ)-z i)^2 < (B:ℝ)^2 := by
    unfold dist at hv
    simpa using (single_le_sum (f:=fun j => ((x j:ℝ)-z j+(0:ℕ)*v j)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans_lt hv
  rw [Pi.sub_apply]
  exact_mod_cast (show -(B:ℝ) ≤ z i - x i ∧ (z i:ℝ)-x i ≤ B by
    constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) B])

theorem walk_point (hu : ∀ x, 0 ≤ u x) (hz : z ∈ box d R) (hn : 0 < n)
    (hnb : 2*n ≤ B^2) (hb : B ≤ R) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hv : ∀ i, |den d / 2 * v i| ≤ a) (he : ∀ i, n * v i = z i) :
    u z ≤ 2 * exp (2*(d*(a*R))) * den d ^ (d*B) * avg^[n+d*B] u 0 := by
  let D := (d:ℝ)*(a*R)
  let M := (B:ℝ)^2
  let C := u z / (exp D * M * den d ^ (d*B))
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm : 2*(n:ℝ) ≤ M := by unfold M; exact_mod_cast hnb
  have hm' : 0 < M := by linarith
  have hd := den_pos d
  have hC : 0 ≤ C := div_nonneg (hu _) (by positivity)
  have hC' : C * (exp D * M * den d ^ (d*B)) = u z :=
    div_mul_cancel₀ _ (by positivity)
  have init (x : Point d) :
      exp (phase v z x) * C * (M - dist v z x 0) ≤ avg^[d*B] u x := by
    by_cases h : dist v z x 0 < M
    · have hx := close_of_dist (B:=B) h
      have hp : phase v z x ≤ D := (le_abs_self _).trans
        (phase_bound ha hv (box_mono hb hx))
      have hw := walk_heat hu (short_walk hx) x
      rw [add_sub_cancel] at hw
      have hnon : 0 ≤ dist v z x 0 := sum_nonneg fun _ _ => sq_nonneg _
      refine (mul_le_mul (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hp) hC)
        (sub_le_self _ hnon) (sub_nonneg.mpr h.le) (by positivity)).trans ?_
      apply (mul_le_mul_iff_right₀ (pow_pos hd (d*B))).mp
      exact (le_of_eq (by ring : den d^(d*B) * (exp D * C * M) =
        C * (exp D * M * den d^(d*B)))).trans (hC'.le.trans hw)
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (le_of_not_gt h))).trans (avg_nonneg hu _ _)
  have htt := heat hC (avg_nonneg hu (d*B)) (fun i => (hv i).trans ha') init n 0
  have he' : dist v z 0 n = 0 := by simp [dist,he]
  have hx : z - 0 ∈ box d R := by simpa only [sub_zero] using hz
  have hh : -D ≤ phase v z 0 := (abs_le.mp (phase_bound ha hv hx)).1
  rw [he',sub_zero] at htt
  have hi : exp (-D)*C*(M/2) ≤ avg^[n] (avg^[d*B] u) 0 :=
    (mul_le_mul (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hh) hC)
      (by linarith) (by positivity) (by positivity)).trans htt
  rw [Function.iterate_add_apply]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by positivity))
  rw [←hC']
  change _ ≤ 2*exp (2*D)*den d^(d*B)*(exp (-D)*C*(M/2))
  have hmul : exp (2*D)*exp (-D) = exp D := by rw [←exp_add];congr 1;ring
  exact le_of_eq (by
    calc
      _ = C * ((exp (2*D)*exp (-D))*M*den d^(d*B)) := by rw [hmul]
      _ = _ := by ring)

end CriticalLattice.Tails
