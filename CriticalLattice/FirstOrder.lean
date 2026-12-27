import CriticalLattice.Positive

/-! First powers of a single direction ideal with one free axis. -/
noncomputable section
namespace CriticalLattice.Amplification
open Finset
open scoped Classical
variable {d r : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Shifting one of the generators to the origin gives these equations.
The second case takes three times a basic step in a triple. -/
def BlockStep (u : Point d → E) (v : Point d) : Prop :=
  (∀ x, u (x+v) + u x = 0) ∨
    ∃ a b : Point d, v = a+a+a ∧ (∀ x, u (x+a)+u (x+b)+u x = 0) ∧
      (∀ x, u (x-a)+u (x-b)+u x = 0)

theorem triple_period {u : Point d → E} {a b : Point d}
    (hp : ∀ x, u (x+a)+u (x+b)+u x = 0)
    (hm : ∀ x, u (x-a)+u (x-b)+u x = 0) (x : Point d) :
    u (x+(a+a+a)) = u x := by
  have h₁ (z) : u (z+a+b) = u z := by
    have h := hm (z+a+b)
    rw [add_sub_cancel_right, show z+a+b-a = z+b by abel, add_comm (u _)] at h
    exact add_left_cancel (h.trans (hp z).symm)
  have h₂ (z) : u (z+a+a) = u (z+b) := by
    have h := hp (z+a)
    rw [h₁,add_assoc,add_comm (u z)] at h
    have h' := hp z
    rw [add_comm (u (z+a)),add_assoc] at h'
    exact add_right_cancel (h.trans h'.symm)
  rw [← add_assoc,← add_assoc,h₂,h₁]

theorem BlockStep.norm {u : Point d → E} {v : Point d} (h : BlockStep u v) (x) :
    ‖u (x+v)‖ = ‖u x‖ := by
  rcases h with hp|⟨a,b,rfl,hp,hm⟩
  · rw [eq_neg_of_add_eq_zero_left (hp x),norm_neg]
  rw [triple_period hp hm x]

theorem BlockStep.absolute {u : Point d → ℝ} {v : Point d} (h : BlockStep u v)
    (hl : SmallExponentialLower u) : SmallExponentialNorm u := by
  rcases h with hp|⟨a,b,rfl,hp,_⟩
  · have h' : PositiveRelation u ![v,0] := by
      intro x
      simpa [Fin.sum_univ_succ] using hp x
    exact h'.absolute hl
  have h' : PositiveRelation u ![a,b,0] := by
    intro x
    simpa [Fin.sum_univ_succ,add_assoc] using hp x
  exact h'.absolute hl

variable [NormedSpace ℝ E] {F : Frame d r}

def FirstOrder (F : Frame d r) (u : Point d → E) : Prop :=
  (∀ x, ((2:ℝ)*d) • u x = u (x+F.a) + u (x-F.a)) ∧
    ∀ i, BlockStep u (F.L (axis i))

theorem FirstOrder.mode {u : Point d → E} (h : FirstOrder F u) : Mode F u :=
  ⟨h.1,fun x i => (h.2 i).norm x⟩

theorem FirstOrder.cover (hd : 3 ≤ d) {u : Point d → ℝ} (h : FirstOrder F u)
    (hu : SmallExponentialLower u) : PlaneSupported u := by
  have hr : 0 < r := by have hh := F.full; unfold K at hh; omega
  exact h.mode.cover hd ((h.2 ⟨0,hr⟩).absolute hu)

theorem shift_lower {u w : Point d → ℝ} (hl : SmallExponentialLower u) (hw : ZeroType w) :
    SmallExponentialLower (u-w) := by
  intro ε hε
  obtain ⟨C,N,hN⟩ := hl (ε/2) (by positivity)
  obtain ⟨L,hL⟩ := hw (ε/2) (by positivity)
  obtain ⟨A,hA⟩ := exists_nat_gt (1/(ε/2))
  refine ⟨C,N+L+A,fun R hR => le_trans (card_le_card ?_) (hN R (by omega))⟩
  intro x hx
  obtain ⟨hb,ht⟩ := mem_filter.mp hx
  have h₁ : 1 < (R:ℝ)*(ε/2) :=
    (div_lt_iff₀ (by positivity : 0 < ε/2)).mp (hA.trans_le (Nat.cast_le.mpr (by omega)))
  have h₂ : 2 ≤ Real.exp (ε/2*R) := by linarith [Real.add_one_le_exp (ε/2*R)]
  have h₃ : 2 * Real.exp (ε/2*R) ≤ Real.exp (ε*R) := by
    refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have h₄ := hL R (by omega) x hb
  rw [Real.norm_eq_abs,abs_le] at h₄
  change u x - w x < -Real.exp (ε*R) at ht
  exact mem_filter.mpr ⟨hb,show u x < -Real.exp (ε/2*R) by linarith [h₄.2]⟩

theorem moving_iff (hd : 3 ≤ d) {u w : Point d → ℝ}
    (hu : Harmonic u) (hw : Harmonic w) (hz : ZeroType w) (h : FirstOrder F (u-w)) :
    SmallExponentialLower u ↔ Background u w := by
  refine ⟨fun hl => ⟨hw,hz,hu.sub hw,h.cover hd (shift_lower hl hz)⟩,fun hb => hb.lower_bound hd⟩

theorem moving_norm_iff (hd : 3 ≤ d) {u w : Point d → E}
    (hu : Harmonic u) (hw : Harmonic w) (hz : ZeroType w) (h : FirstOrder F (u-w)) :
    SmallExponentialNorm u ↔ Background u w :=
  ⟨fun hl => background_of_amplification hu hl hw hz (h.mode.amplified hd),
    fun hb => hb.norm_bound hd⟩


theorem fixed_iff (hd : 3 ≤ d) {u : Point d → ℝ} {c : ℝ}
    (hu : Harmonic u) (h : FirstOrder F (u - fun _ => c)) (b : ℝ) :
    SmallLowerSet u b ↔ b ≤ c ∧ Fixed u c := by
  constructor
  · intro hc
    have hl : SmallExponentialLower u := by
      intro ε hε
      obtain ⟨C,N,hN⟩ := hc
      obtain ⟨M,hM⟩ := zeroType_const (d:=d) b ε hε
      refine ⟨C,N+M,fun R hR => le_trans (card_le_card ?_) (hN R (by omega))⟩
      intro x hx
      obtain ⟨hbox,hx⟩ := mem_filter.mp hx
      have h₀ := hM R (by omega) x hbox
      rw [Real.norm_eq_abs,abs_le] at h₀
      exact mem_filter.mpr ⟨hbox,hx.trans_le h₀.1⟩
    have hf : Fixed u c :=
      ((moving_iff hd hu (harmonic_const c) (zeroType_const c) h).mp hl).2.2
    exact ⟨(fixed_lower_criterion hd hf b).mp hc,hf⟩
  rintro ⟨hb,hf⟩
  exact (fixed_lower_criterion hd hf b).mpr hb

theorem fixed_norm_iff (hd : 3 ≤ d) {u : Point d → E} {c : E}
    (hu : Harmonic u) (h : FirstOrder F (u - fun _ => c)) (B : ℝ) :
    SmallUpperNorm u B ↔ ‖c‖ ≤ B ∧ Fixed u c := by
  constructor
  · intro hc
    have hl : SmallExponentialNorm u := by
      intro ε hε
      obtain ⟨C,N,hN⟩ := hc
      obtain ⟨M,hM⟩ := zeroType_const (d:=d) B ε hε
      refine ⟨C,N+M,fun R hR => le_trans (card_le_card ?_) (hN R (by omega))⟩
      intro x hx
      obtain ⟨hbox,hx⟩ := mem_filter.mp hx
      have h₀ := hM R (by omega) x hbox
      rw [Real.norm_eq_abs,abs_le] at h₀
      exact mem_filter.mpr ⟨hbox,h₀.2.trans_lt hx⟩
    have hf : Fixed u c :=
      ((moving_norm_iff hd hu (harmonic_const c) (zeroType_const c) h).mp hl).2.2
    exact ⟨(fixed_constant_criterion hd hf B).mp hc,hf⟩
  rintro ⟨hb,hf⟩
  exact (fixed_constant_criterion hd hf B).mpr hb

theorem little_rigidity (hd : 3 ≤ d) {u w : Point d → E}
    (hz : ZeroType w) (h : FirstOrder F (u-w)) (ht : LittleTails u) : u = w :=
  ht.rigid hz (h.mode.amplified hd)

end CriticalLattice.Amplification
