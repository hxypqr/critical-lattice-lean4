import CriticalLattice.Descent

/-! Only the even-dimensional real one-sided forward estimates are needed.
The reduction includes complex-valued functions and moving thresholds. -/
noncomputable section
namespace CriticalLattice
open Finset
open scoped Classical
variable {d : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Fixed (u : Point d → E) (c : E) : Prop :=
  SparseHarmonic (fun x => u x - c)

def Background (u w : Point d → E) : Prop :=
  Harmonic w ∧ ZeroType w ∧ SparseHarmonic (u-w)

def RealFixedForward (d : ℕ) : Prop :=
  ∀ (u : Point d → ℝ) (b : ℝ), Harmonic u → SmallLowerSet u b → ∃ c, b ≤ c ∧ Fixed u c

def RealMovingForward (d : ℕ) : Prop :=
  ∀ (u : Point d → ℝ), Harmonic u → SmallExponentialLower u → ∃ w, Background u w

def EvenReduction (d : ℕ) := if Even d then d else d + 1

theorem even_reduction_even (d : ℕ) : Even (EvenReduction d) := by
  simp [EvenReduction,Nat.even_iff]
  split <;> omega

theorem even_reduction_ge (hd : 3 ≤ d) : 4 ≤ EvenReduction d := by
  simp [EvenReduction,Nat.even_iff]
  split <;> omega

theorem fixed_reduce (hd : 3 ≤ d) (h : RealFixedForward (EvenReduction d)) :
    RealFixedForward d := by
  unfold EvenReduction at h
  split at h
  · exact h
  rename_i he
  have ho : Odd d := Nat.not_even_iff_odd.mp he
  intro u b hu hc
  obtain ⟨c,hc',hs⟩ := h (up u) b ((harmonic_up_iff u).mpr hu)
    (lift_count ho (p:=fun _ x => u x < b) hc)
  exact ⟨c,hc',sparse_up_to_down hd ho hs⟩

theorem moving_reduce (hd : 3 ≤ d) (h : RealMovingForward (EvenReduction d)) :
    RealMovingForward d := by
  unfold EvenReduction at h
  split at h
  · exact h
  rename_i he
  have ho : Odd d := Nat.not_even_iff_odd.mp he
  intro u hu hc
  have hc' : SmallExponentialLower (up u) :=
    fun ε hε => lift_count ho (p:=fun R x => u x < -Real.exp (ε*R)) (hc ε hε)
  obtain ⟨w,hw,hz,hv⟩ := h (up u) ((harmonic_up_iff u).mpr hu) hc'
  have heq : up u = w + (up u - w) := by abel
  obtain ⟨h₁,h₂,h₃,h₄⟩ := decompose_down hd ho heq hw hz hv
  refine ⟨down w,h₂,h₃,?_⟩
  rw [h₁, add_sub_cancel_left]
  exact h₄

lemma CriticalCount.mono {p q : ℕ → Point d → Prop} (hp : CriticalCount p)
    (h : ∀ R x, q R x → p R x) : CriticalCount q := by
  obtain ⟨C,N,hN⟩ := hp
  refine ⟨C,N,fun R hR => le_trans (card_le_card ?_) (hN R hR)⟩
  intro x hx
  obtain ⟨hb,hq⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hb,h R x hq⟩

theorem fixed_constant_criterion (hd : 3 ≤ d) {u : Point d → E} {c : E}
    (h : Fixed u c) (B : ℝ) : SmallUpperNorm u B ↔ ‖c‖ ≤ B := by
  have he := upper_norm_iff hd h.2 c B
  simpa using he

theorem fixed_lower_criterion (hd : 3 ≤ d) {u : Point d → ℝ} {c : ℝ}
    (h : Fixed u c) (b : ℝ) : SmallLowerSet u b ↔ b ≤ c := by
  simpa using lower_one_sided_iff hd h.2 c b

theorem Fixed.unique (hd : 3 ≤ d) {u : Point d → E} {c c' : E}
    (h : Fixed u c) (h' : Fixed u c') : c = c' := by
  exact (constant_unique hd (c:=c) (c':=c') h.2 h'.2
    (by funext x; simp)).1

theorem Background.unique (hd : 3 ≤ d) {u w w' : Point d → E}
    (h : Background u w) (h' : Background u w') : w = w' :=
  (decomposition_unique hd h.1 h'.1 h.2.1 h'.2.1 h.2.2.2 h'.2.2.2
    (by abel)).1

theorem Background.norm_bound (hd : 3 ≤ d) {u w : Point d → E}
    (h : Background u w) : SmallExponentialNorm u := by
  simpa using moving_threshold hd h.2.2.2 h.2.1

theorem Background.lower_bound (hd : 3 ≤ d) {u w : Point d → ℝ}
    (h : Background u w) : SmallExponentialLower u := by
  simpa using moving_lower_threshold hd h.2.2.2 h.2.1

theorem fixed_real (hd : 3 ≤ d) (h : RealFixedForward (EvenReduction d))
    {u : Point d → ℝ} (hu : Harmonic u) (b : ℝ) :
    SmallLowerSet u b ↔ ∃! c, b ≤ c ∧ Fixed u c := by
  constructor
  · intro hc
    obtain ⟨c,hl,hf⟩ := fixed_reduce hd h u b hu hc
    exact ⟨c,⟨hl,hf⟩,fun _ ha => Fixed.unique hd ha.2 hf⟩
  rintro ⟨_,⟨hc,hf⟩,_⟩
  exact (fixed_lower_criterion hd hf b).mpr hc

theorem moving_real (hd : 3 ≤ d) (h : RealMovingForward (EvenReduction d))
    {u : Point d → ℝ} (hu : Harmonic u) :
    SmallExponentialLower u ↔ ∃! w, Background u w := by
  constructor
  · intro hc
    obtain ⟨w,hw⟩ := moving_reduce hd h u hu hc
    exact ⟨w,hw,fun _ ha => Background.unique hd ha hw⟩
  rintro ⟨_,hw,_⟩
  exact hw.lower_bound hd

end CriticalLattice
