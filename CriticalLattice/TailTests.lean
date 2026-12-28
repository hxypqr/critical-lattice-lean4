import CriticalLattice.Parallel

/-!
# Polynomial tests on a residue grid

For the one-sided problem one can afford a factor exponential in the
degree. Tensor products of equally spaced univariate cardinal functions
therefore suffice. We keep degree by tracking powers of the Laplacian.
-/

noncomputable section
namespace CriticalLattice.Tails
open Finset Real Translation
open scoped Classical

variable {d m n R B L : ℕ} {p q u : Point d → ℝ}

def Test (m : ℕ) (p : Point d → ℝ) : Prop :=
  ∀ n : ℕ, ∀ u : Point d → ℝ, lap^[n] u = 0 →
    lap^[n+m] (fun x => p x * u x) = 0

lemma Test.mul (hp : Test m p) (hq : Test n q) :
    Test (m+n) (fun x => p x * q x) := by
  intro k f h
  simp only [mul_assoc]
  rw [add_comm m, ← add_assoc]
  exact hp _ _ (hq k f h)

lemma Test.one : Test 0 (fun _ : Point d => (1:ℝ)) := by
  intro k f h
  simpa using h

lemma Test.prod {ι : Type*} (s : Finset ι) (f : ι → Point d → ℝ)
    (hf : ∀ i, Test m (f i)) : Test (s.card*m) (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Test.one (d:=d))
  | @insert i s hi ih =>
    simp only [card_insert_of_notMem hi,add_mul,one_mul,prod_insert hi,add_comm _ m]
    exact (hf i).mul ih

lemma Test.affine (L : Point d →+ ℝ) (b : ℝ) :
    Test 1 (fun x => L x - b) := by
  intro n u hu
  exact mult_power (s:=univ) (a:=shift) (c:=weight) hu L b

lemma Test.add (hp : Test m p) (hq : Test m q) :
    Test m (fun x => p x + q x) := by
  intro k f h
  have hv : (fun x => (p x + q x) * f x) =
      (fun x => p x * f x) + (fun x => q x * f x) := by
    funext x; simp [add_mul]
  rw [hv,show lap^[k+m] ((fun x => p x * f x) + (fun x => q x * f x)) = _ from
    iterate_add (shift (d:=d)) weight univ (k+m) (fun x => p x * f x) (fun x => q x * f x)]
  exact (congrArg₂ (· + ·) (hp _ _ h) (hq _ _ h)).trans (add_zero _)

lemma Test.zero (m : ℕ) : Test m (fun _ : Point d => (0:ℝ)) := by
  intro k f h
  simp only [zero_mul]
  change lap^[k+m] (0 : Point d → ℝ) = 0
  exact Function.iterate_fixed (op_zero (shift (d:=d)) weight univ) (k+m)

lemma Test.sum {ι : Type*} (s : Finset ι) (f : ι → Point d → ℝ)
    (hf : ∀ i, Test m (f i)) : Test m (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Test.zero (d:=d) m)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i).add ih

lemma Test.const (c : ℝ) : Test 1 (fun _ : Point d => c) := by
  simpa using (Test.affine (d:=d) 0 (-c))

def cardinal (m : ℕ) (t : ℝ) : ℝ :=
  ∏ j ∈ range m, ((1 + t / (j+1)) * (1 - t / (j+1)))

def spike (B m : ℕ) (z x : Point d) : ℝ :=
  ∏ i, cardinal m (((x i:ℝ) - z i) / B)

lemma spike_test (B m : ℕ) (z : Point d) : Test (d*(m*2)) (spike B m z) := by
  have ht (i : Fin d) (t : ℝ) : Test 1 (fun x : Point d => 1 + ((x i:ℝ) - z i) * t) := by
    let L : Point d →+ ℝ := {
      toFun := fun x => x i * t
      map_zero' := by simp
      map_add' := by intro x y; simp [add_mul] }
    convert Test.affine L (z i * t - 1) using 1
    ext x
    simp only [L,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    ring
  have hs (i : Fin d) (j : ℕ) : Test 2 (fun x : Point d =>
      (1 + (((x i:ℝ) - z i)/B)/(j+1)) * (1 - (((x i:ℝ) - z i)/B)/(j+1))) := by
    let a := (B:ℝ)⁻¹ * ((j:ℝ)+1)⁻¹
    convert (ht i a).mul (ht i (-a)) using 1
    ext x
    simp only [div_eq_mul_inv, a]
    ring
  have hc (i : Fin d) : Test (m*2) (fun x : Point d => cardinal m (((x i:ℝ)-z i)/B)) := by
    simpa only [card_range,cardinal] using Test.prod (range m) _ (hs i)
  unfold spike
  simpa only [card_univ,Fintype.card_fin] using Test.prod univ _ hc

@[simp] lemma spike_self (B m : ℕ) (x : Point d) : spike B m x x = 1 := by
  simp [spike,cardinal]

lemma cardinal_root {w : ℤ} (hn : w ≠ 0) (hm : w.natAbs ≤ m) :
    cardinal m w = 0 := by
  let j := w.natAbs - 1
  have hj : j+1 = w.natAbs := by unfold j; omega
  apply Finset.prod_eq_zero (mem_range.mpr (by omega : j < m))
  have hj' : (j:ℝ)+1 = |(w:ℝ)| := by exact_mod_cast (show (j:ℤ)+1 = |w| by rw [← Int.natCast_natAbs]; omega)
  rw [hj']
  have hw : (w:ℝ) ≠ 0 := by exact_mod_cast hn
  rcases lt_or_gt_of_ne hw with h|h
  · rw [abs_of_neg h,div_neg,div_self hw]; ring
  · rw [abs_of_pos h,div_self hw]; ring

def color (B : ℕ) (x : Point d) : Point d := fun i => x i % B

lemma spike_off {x z : Point d} (hb : 0 < B) (hm : 4*R ≤ B*m)
    (hx : x ∈ box d (2*R)) (hz : z ∈ box d (2*R))
    (hc : color B z = color B x) (hne : z ≠ x) : spike B m z x = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hd : z i ≡ x i [ZMOD (B:ℤ)] := congrFun hc i
  obtain ⟨w,hw⟩ := hd.dvd
  have hn : w ≠ 0 := by intro h; rw [h,mul_zero] at hw; omega
  have hq : w.natAbs ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ hb
    have he := congrArg Int.natAbs hw
    rw [Int.natAbs_mul, Int.natAbs_natCast] at he
    have := mem_box.mp hx i
    have := mem_box.mp hz i
    omega
  apply Finset.prod_eq_zero (mem_univ i)
  have ht : (x i:ℝ) - z i = B * (w:ℝ) := by exact_mod_cast hw
  rw [ht,mul_div_cancel_left₀ _ (by positivity : (B:ℝ) ≠ 0)]
  exact cardinal_root hn hq

lemma cardinal_bound {t : ℝ} (ht : |t| ≤ m) :
    |cardinal m t| ≤ exp (4*m) := by
  let a (j : ℕ) := 2*(m:ℝ)/(j+1)
  have hprod : ∏ j ∈ range m, a j ≤ exp (2*m) := by
    have he : ∏ j ∈ range m, ((j:ℝ)+1) = (m.factorial : ℝ) := by
      clear ht a
      induction m with
      | zero => simp
      | succ n ih => rw [prod_range_succ,ih,Nat.factorial_succ]; push_cast; ring
    simp only [a,prod_div_distrib,prod_const,card_range,he]
    exact pow_div_factorial_le_exp _ (by positivity) _
  unfold cardinal
  rw [Finset.abs_prod]
  refine le_trans (b:=∏ j ∈ range m, a j * a j) ?_ ?_
  · apply prod_le_prod (fun _ _ => abs_nonneg _)
    intro j hj
    have hj : (j:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)
    have ha : 1 + |t/((j:ℝ)+1)| ≤ a j := by
      rw [abs_div,abs_of_pos (by positivity : 0 < (j:ℝ)+1)]
      unfold a
      have : 0 < (j:ℝ)+1 := by positivity
      field_simp
      linarith
    rw [abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (by rwa [abs_one]))
      (by rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rwa [abs_one,abs_neg]))
      (abs_nonneg _) (by unfold a; positivity)
  · rw [prod_mul_distrib]
    have hp : 0 ≤ ∏ j ∈ range m, a j := prod_nonneg fun _ _ => by unfold a; positivity
    exact (mul_le_mul hprod hprod hp (by positivity)).trans_eq
      (by rw [← exp_add]; congr 1; ring)

lemma spike_bound {x z : Point d} (hb : 0 < B) (hm : 4*R ≤ B*m)
    (hx : x ∈ box d R) (hz : z ∈ box d (2*R)) :
    |spike B m z x| ≤ exp (4*d*m) := by
  rw [spike,Finset.abs_prod]
  refine le_trans (b:=∏ _i : Fin d, exp (4*m)) ?_ ?_
  · apply prod_le_prod (fun _ _ => abs_nonneg _)
    intro i _
    apply cardinal_bound
    rw [abs_div,abs_of_pos (by positivity : 0 < (B:ℝ)),div_le_iff₀ (by positivity : 0 < (B:ℝ))]
    rw [mul_comm]
    have := mem_box.mp hx i
    have := mem_box.mp hz i
    exact_mod_cast (show |x i - z i| ≤ (B:ℤ)*m by rw [abs_le]; omega)
  · rw [prod_const,card_univ,Fintype.card_fin,← exp_nat_mul]
    exact le_of_eq (by congr 1; ring)

end CriticalLattice.Tails
