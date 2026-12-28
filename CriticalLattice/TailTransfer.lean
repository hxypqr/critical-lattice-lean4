import CriticalLattice.TailGrid

/-!
# Threshold transfer from positive polyharmonic growth

We need the growth estimate at arbitrarily small exponential rates.
The maximal allowed order is a fixed positive fraction of the radius,
chosen after the rate. This follows on paper from Lemma (th-subset).
-/

noncomputable section
namespace CriticalLattice.Tails
open Finset Real Translation
open scoped Classical

variable {d m n R B L : ℕ} {p q u : Point d → ℝ}

def SubsetControl (d : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ L B N : ℕ, 2 ≤ L ∧ 1 ≤ B ∧
    ∀ R ≥ N, ∀ r : ℕ, 1 ≤ r → B*r ≤ R → ∀ v : Point d → ℝ, lap^[r] v = 0 →
      (∀ x ∈ box d (L*R), 0 ≤ v x) →
      ∀ H : ℝ, 0 ≤ H → 2*((box d R).filter fun x => H < v x).card ≤ (box d R).card →
      ∀ x ∈ box d (2*R), v x ≤ exp (a*R) * H

def Above (u : Point d → ℝ) (R : ℕ) (H : ℝ) :=
  (box d R).filter fun x => H < |u x|

def Below (u : Point d → ℝ) (R : ℕ) (T : ℝ) :=
  (box d R).filter fun x => u x < -T

def Spread (d : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ L P N : ℕ, 2 ≤ L ∧
    ∀ R ≥ N, ∀ u : Point d → ℝ, Harmonic u → ∀ H T : ℝ, 0 ≤ H → 0 ≤ T →
      2*(Above u R H).card ≤ (box d R).card →
      (Above u (2*R) (exp (a*R)*(H+T))).card ≤ P*(Below u (L*R) T).card

lemma scale_choice (a : ℝ) (ha : 0 < a) (d B : ℕ) :
    ∃ W N : ℕ, 0 < W ∧ ∀ R ≥ N, ∃ m : ℕ, 4*R ≤ W*m ∧
      B*(1+((1+d*(m*2))+(1+d*(m*2)))) ≤ R ∧
      exp (a/2*R) * ((((4*R+1:ℕ):ℝ)^d * exp (4*d*m))^2) ≤ exp (a*R) := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (56*d/a)
  let M := J + B*(3+4*d) + 1
  have hm : 0 < M := by unfold M; omega
  refine ⟨8*M,M*M,by omega,fun R hR => ?_⟩
  let m := R/M
  have hml : M ≤ m := (Nat.le_div_iff_mul_le hm).mpr hR
  have hmr : M*m ≤ R := Nat.mul_div_le _ _
  have hr : R < (m+1)*M := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
  rw [add_mul,one_mul,mul_comm m] at hr
  have hm1 : M ≤ M*m := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨m,by rw [mul_assoc]; omega,?_,?_⟩
  · have h := (Nat.mul_le_mul_right m (show B*(3+4*d) ≤ M by unfold M;omega)).trans hmr
    refine le_trans ?_ h
    rw [mul_assoc B]
    apply Nat.mul_le_mul_left
    rw [add_mul,mul_assoc 4,mul_comm m 2,mul_left_comm d 2]
    omega
  have hrt : (M:ℝ)*m ≤ R := by exact_mod_cast hmr
  have hr' : (R:ℝ) ≤ 2*m*m := by
    exact_mod_cast (show R ≤ 2*m*m by
      rw [mul_assoc]
      have := Nat.mul_le_mul_right m hml
      omega)
  have hbase : ((4*R+1:ℕ):ℝ) ≤ exp (10*m) := by
    push_cast
    rw [show 10*(m:ℝ)=5*m+5*m by ring,exp_add]
    refine le_trans ?_ (mul_self_le_mul_self (by positivity) (add_one_le_exp (5*m)))
    nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  have hcost : 56*d*m ≤ a*R := by
    have hM : 56*d ≤ a*M :=
      (div_le_iff₀ ha).mp (hJ.le.trans (Nat.cast_le.mpr (by unfold M;omega))) |>.trans_eq (mul_comm _ _)
    exact (mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrt ha.le)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase d) (exp_pos _).le) 2)
    (exp_pos _).le).trans ?_
  rw [←exp_nat_mul,←exp_add,sq,←exp_add,←exp_add,exp_le_exp]
  linarith only [hcost]

theorem spread (h : SubsetControl d) : Spread d := by
  intro a ha
  obtain ⟨L,B,N,hL,_,hc⟩ := h (a/2) (by positivity)
  obtain ⟨W,J,hW,hw⟩ := scale_choice a ha d B
  refine ⟨L,(2*W+1)^d,N+J,hL,?_⟩
  intro R hR u hu H T hH hT hhalf
  obtain ⟨m,hm,hr,hcost⟩ := hw R (by omega)
  by_contra! hlarge
  obtain ⟨p,hp,⟨x,hx,hpx⟩,hz,hb⟩ := grid_test
    (show Above u (2*R) (exp (a*R)*(H+T)) ⊆ box d (2*R) from filter_subset _ _) hW hm hlarge
  let v := fun y => p y * p y * (u y + T)
  have hpw : lap^[1+((1+d*(m*2))+(1+d*(m*2)))] v = 0 :=
    (hp.mul hp) 1 _ ((lap_zero_iff _).mpr (hu.add (harmonic_const T)))
  have hn : ∀ y ∈ box d (L*R), 0 ≤ v y := by
    intro y hy
    rcases le_or_gt (-T) (u y) with h|h
    · exact mul_nonneg (mul_self_nonneg _) (by linarith)
    · have he := hz y (mem_filter.mpr ⟨hy,h⟩)
      simp [v,he]
  let M := ((4*R+1:ℕ):ℝ)^d * exp (4*d*m)
  have hs : (box d R).filter (fun y => M^2*(H+T) < v y) ⊆ Above u R H := by
    intro y hy
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨hy,?_⟩
    by_contra! he
    apply hy'.not_ge
    have hu : u y ≤ H := (le_abs_self _).trans he
    refine (mul_le_mul_of_nonneg_left (show u y + T ≤ H + T by linarith) (mul_self_nonneg _)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb y hy) _
  obtain ⟨hx,ht⟩ := mem_filter.mp hx
  have hv := hc R (by omega) _ (by omega) hr v hpw hn (M^2*(H+T)) (by positivity)
    ((Nat.mul_le_mul_left 2 (card_le_card hs)).trans hhalf) x hx
  have hpx' : p x * p x = 1 := by rw [←sq,←sq_abs,hpx,one_pow]
  have hv' : 0 ≤ v x := hn x (box_mono (Nat.mul_le_mul_right R hL) hx)
  unfold v at hv hv'
  rw [hpx',one_mul] at hv hv'
  have ht' : u x + T ≤ exp (a*R)*(H+T) := hv.trans
    (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hcost (by positivity))
  have ha' : T ≤ exp (a*R)*(H+T) := (le_add_of_nonneg_left hH).trans
    (le_mul_of_one_le_left (by positivity) (one_le_exp (by positivity)))
  exact ht.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)

end CriticalLattice.Tails
