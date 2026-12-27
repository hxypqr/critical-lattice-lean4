import CriticalLattice.Boost

/-! Conversion from one-sided to absolute moving thresholds for positive
translation relations. Repeated shifts are permitted. -/
noncomputable section
namespace CriticalLattice.Amplification

open Finset
open scoped Classical
variable {d : ℕ} {I : Type*} [Fintype I] [Nonempty I]
variable {u : Point d → ℝ}

/-- Multiplicities can encode arbitrary positive integer weights. -/
def PositiveRelation (u : Point d → ℝ) (a : I → Point d) : Prop :=
  ∀ x, ∑ i, u (x+a i) = 0

variable {a : I → Point d}

lemma negative_neighbor (ha : PositiveRelation u a) (x : Point d) (i : I) {T : ℝ}
    (ht : 0 ≤ T) (hx : (Fintype.card I : ℝ) * T < ‖u x‖) :
    ∃ j, u (x + (a j - a i)) < -T := by
  by_contra! h
  have hlo : -T ≤ u x := by simpa using h i
  have hcard : (1:ℝ) ≤ Fintype.card I := by
    exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos)
  have huv : (Fintype.card I:ℝ) * T < u x := by
    rw [Real.norm_eq_abs, lt_abs] at hx
    rcases hx with h'|h'
    · exact h'
    nlinarith
  let f (j : I) := u (x - a i + a j) + T
  have hnonneg (j) : 0 ≤ f j := by
    unfold f
    rw [sub_add_eq_add_sub,add_sub_assoc]
    linarith [h j]
  have hm := single_le_sum (f:=f) (s:=univ) (fun j _ => hnonneg j) (mem_univ i)
  unfold f at hm
  rw [sub_add_cancel,sum_add_distrib,ha,sum_const,card_univ,nsmul_eq_mul] at hm
  linarith

omit [Nonempty I] in
lemma count_shifted {p : Point d → Prop} {S : Finset (Point d)} (a : I → Point d)
    (A : Finset (Point d)) (h : ∀ x ∈ A, p x → ∃ i, x+a i ∈ S) :
    (A.filter p).card ≤ Fintype.card I * S.card := by
  let f (i : I) := S.image (fun y => y-a i)
  have hc : ∀ i ∈ univ, (f i).card ≤ S.card := fun _ _ => card_image_le
  rw [← card_univ]
  refine le_trans (card_le_card ?_) (card_biUnion_le_card_mul univ f _ hc)
  intro x hx
  obtain ⟨ha,hp⟩ := mem_filter.mp hx
  obtain ⟨i,hi⟩ := h x ha hp
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨x+a i,hi,add_sub_cancel_right _ _⟩⟩

theorem PositiveRelation.absolute (ha : PositiveRelation u a)
    (hl : SmallExponentialLower u) : SmallExponentialNorm u := by
  intro ε hε
  let i : I := Classical.choice inferInstance
  let b (j : I) := a j - a i
  choose k hk using fun j => box_exhaust (b j)
  let B := ∑ j, k j
  have hB (j) : b j ∈ box d B :=
    box_mono (single_le_sum (f:=k) (fun _ _ => Nat.zero_le _) (mem_univ j)) (hk j)
  obtain ⟨C,N,hN⟩ := hl (ε/4) (by positivity)
  obtain ⟨M,hM⟩ := exists_nat_gt ((Fintype.card I:ℝ) / (ε/2))
  refine ⟨Fintype.card I * C * 2^K d, B+N+M, fun R hR => ?_⟩
  let T := Real.exp (ε/4*((R+B:ℕ):ℝ))
  have hT : (Fintype.card I:ℝ)*T ≤ Real.exp (ε*R) := by
    have h₁ : (Fintype.card I:ℝ) ≤ Real.exp (ε/2*R) := by
      have he : (Fintype.card I:ℝ) < (R:ℝ)*(ε/2) :=
        (div_lt_iff₀ (by positivity : 0 < ε/2)).mp (hM.trans_le (Nat.cast_le.mpr (by omega)))
      linarith [Real.add_one_le_exp (ε/2*R)]
    refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    have hBR : (B:ℝ) ≤ R := by exact_mod_cast (by omega : B ≤ R)
    push_cast
    nlinarith
  let S := (box d (R+B)).filter fun x => u x < -T
  have hcount : S.card ≤ C*(R+B)^K d := by
    convert hN (R+B) (by omega) using 1
  have hstep : Fintype.card I * S.card ≤ Fintype.card I * C * 2^K d * R^K d := by
    exact (Nat.mul_le_mul_left _ (hcount.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show R+B ≤ 2*R by omega) _)))).trans_eq
        (by rw [mul_pow];ring)
  refine le_trans (count_shifted (p:=fun x => Real.exp (ε*R) < ‖u x‖) (S:=S) b (box d R) ?_) hstep
  intro x hx hx'
  obtain ⟨j,hj⟩ := negative_neighbor ha x i (Real.exp_pos _).le (hT.trans_lt hx')
  exact ⟨j,mem_filter.mpr ⟨add_box hx (hB j),hj⟩⟩

end CriticalLattice.Amplification
