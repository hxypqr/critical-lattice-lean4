import CriticalLattice.Bank

/-! The little-o endpoint needs only separation. No annihilator,
cover, or zero-type decomposition is used to force zero type. -/
noncomputable section
open Finset Real
open scoped Classical
namespace CriticalLattice.Filtering
variable {d : ℕ} {u : Point d → ℝ}

theorem little_zero (hs : Separated d) (hu : Harmonic u) (ht : LittleTails u) :
    ZeroType u := by
  obtain ⟨J,C,_,hC,hpack⟩ := hs
  intro a ha
  obtain ⟨k,hk'⟩ := exists_nat_gt (2*C/a)
  have hk : 0 < k := by exact_mod_cast (show (0:ℝ) < k from (by positivity : 0 < 2*C/a).trans hk')
  have hca : C ≤ a*k/2 := by linarith [(div_lt_iff₀ ha).mp hk']
  obtain ⟨L,hL⟩ := ht (a/8) (by positivity) (J*(2*k+2)^K d)
  refine ⟨k*(3*1+L+1),fun R hR x hx => ?_⟩
  rw [Real.norm_eq_abs]
  by_contra! h
  have hv := abs_pos.mp ((exp_pos _).trans h)
  obtain ⟨N,hN,hl,hn,hle,hge⟩ := choose_radius hk hR
  obtain ⟨S,_,hn',hz⟩ := hpack u hu x hv N 1 (by norm_num) hN
  rw [one_pow,mul_one] at hn'
  let U := (2*k+2)*N
  have hsub : S ⊆ largeSites u (a/8) U := by
    intro z hz'
    obtain ⟨hb,hh⟩ := hz z hz'
    refine mem_filter.mpr ⟨?_,?_⟩
    · have he := add_box hb (box_mono hge hx)
      rw [sub_add_cancel] at he
      exact box_mono (by unfold U; rw [add_mul]; omega) he
    · rw [Real.norm_eq_abs]
      refine lt_trans ?_ hh
      apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left h (exp_pos _))
      rw [← exp_add,exp_le_exp,neg_mul]
      exact le_neg_add_iff_add_le.mpr (scales ha hk hca hle)
  have hh := hL U hl
  unfold U at *
  rw [mul_pow] at hh
  have hi := hn'.trans (Nat.mul_le_mul_left J (card_le_card hsub))
  exact hh.not_ge (by simpa [mul_left_comm,mul_comm,mul_assoc] using Nat.mul_le_mul_left ((2*k+2)^K d) hi)

theorem little_lower (hs : Separated d) (hg : Gaussian d) (hu : Harmonic u)
    (ht : LittleTails u) {b : ℝ} (hl : SmallLowerSet u b) :
    ∃ c, u = fun _ => c := hg u b hu (little_zero hs hu ht) hl

/-- Little-o absolute fixed-level counts need no one-sided transfer. -/
theorem little_absolute (hs : Separated d) (hg : Gaussian d) (hu : Harmonic u)
    (b : ℝ) (h : ∀ A : ℕ, ∃ N : ℕ, ∀ R ≥ N,
      A * ((box d R).filter (fun x => b < |u x|)).card < R^K d) :
    ∃ c, u = fun _ => c := by
  apply little_lower hs hg hu (b := -b)
  · intro ε hε A
    obtain ⟨N,hN⟩ := h A
    obtain ⟨M,hM⟩ := zeroType_const (d:=d) b ε hε
    refine ⟨N+M,fun R hR => lt_of_le_of_lt (Nat.mul_le_mul_left A (card_le_card ?_))
      (hN R (by omega))⟩
    intro x hx
    obtain ⟨hb,ht⟩ := mem_filter.mp hx
    have he := hM R (by omega) x hb
    rw [Real.norm_eq_abs] at ht he
    exact mem_filter.mpr ⟨hb,((le_abs_self b).trans he).trans_lt ht⟩
  · obtain ⟨N,hN⟩ := h 1
    refine ⟨1,N,fun R hR => ?_⟩
    rw [one_mul]
    have he := hN R hR
    rw [one_mul] at he
    apply le_trans _ he.le
    apply card_le_card
    intro x hx
    obtain ⟨hb,ht⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hb,(show b < -u x by linarith).trans_le (neg_le_abs _)⟩

end CriticalLattice.Filtering
