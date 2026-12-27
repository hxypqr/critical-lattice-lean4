import CriticalLattice.Local

/-! Absolute counts need no one-sided transfer. In particular the
moving absolute problem needs neither Section 8 nor Section 9. -/
noncomputable section
open Finset Real
open scoped Classical
namespace CriticalLattice.Filtering
variable {d : ℕ}

structure AbsoluteInputs (d : ℕ) : Prop where
  packing : PackingEstimate d
  power : PowerEstimate d
  amplification : AmplificationInput d

theorem AbsoluteInputs.decompose (hd : 3 ≤ d) (h : AbsoluteInputs d)
    (u : Point d → ℝ) (hu : Harmonic u) (hc : SmallExponentialNorm u) :
    ∃ w, Background u w := by
  obtain ⟨w,hw,hz,ha⟩ := moving hd (packing_input h.packing) (power_input h.power)
    h.amplification u hu hc
  exact ⟨w,background_of_amplification hu hc hw hz ha⟩

theorem moving_abs_real (hd : 3 ≤ d) (h : AbsoluteInputs (EvenReduction d))
    {u : Point d → ℝ} (hu : Harmonic u) :
    SmallExponentialNorm u ↔ ∃! w, Background u w := by
  constructor
  · intro hc
    suffices ∃ w, Background u w by
      obtain ⟨w,hw⟩ := this
      exact ⟨w,hw,fun _ hw' => Background.unique hd hw' hw⟩
    unfold EvenReduction at h
    split at h
    · exact h.decompose hd u hu hc
    rename_i he
    have ho : Odd d := Nat.not_even_iff_odd.mp he
    have hc' : SmallExponentialNorm (up u) :=
      fun ε hε => lift_count ho (p:=fun R x => exp (ε*R) < ‖u x‖) (hc ε hε)
    obtain ⟨w,hw,hz,hv⟩ := h.decompose (by omega) _ ((harmonic_up_iff u).mpr hu) hc'
    have heq : up u = w + (up u - w) := by abel
    obtain ⟨h₁,h₂,h₃,h₄⟩ := decompose_down hd ho heq hw hz hv
    refine ⟨down w,h₂,h₃,?_⟩
    rw [h₁, add_sub_cancel_left]
    exact h₄
  rintro ⟨_,hw,_⟩
  exact hw.norm_bound hd

theorem moving_abs_complex (hd : 3 ≤ d) (h : AbsoluteInputs (EvenReduction d))
    {u : Point d → ℂ} (hu : Harmonic u) :
    SmallExponentialNorm u ↔ ∃! w, Background u w := by
  constructor
  · intro hc
    have h₁ : SmallExponentialNorm (fun x => (u x).re) :=
      fun ε hε => CriticalCount.mono (hc ε hε)
        (fun _ _ ht => ht.trans_le (Complex.abs_re_le_norm _))
    have h₂ : SmallExponentialNorm (fun x => (u x).im) :=
      fun ε hε => CriticalCount.mono (hc ε hε)
        (fun _ _ ht => ht.trans_le (Complex.abs_im_le_norm _))
    obtain ⟨a,ha,_⟩ := (moving_abs_real hd h (harmonic_map Complex.reCLM hu)).mp h₁
    obtain ⟨b,hb,_⟩ := (moving_abs_real hd h (harmonic_map Complex.imCLM hu)).mp h₂
    let w : Point d → ℂ := fun x => ⟨a x,b x⟩
    have hw : Harmonic w := harmonic_cplx ha.1 hb.1
    have hh : Background u w :=
      ⟨hw,zeroType_cplx ha.2.1 hb.2.1,hu.sub hw,supported_cplx ha.2.2.2 hb.2.2.2⟩
    exact ⟨w,hh,fun _ ha' => Background.unique hd ha' hh⟩
  rintro ⟨_,hw,_⟩
  exact hw.norm_bound hd

/-- Apply the fixed-level argument to filtered functions and use
the absolute bound itself for the input to the moving tail estimate. -/
theorem AbsoluteInputs.fixed (hd : 3 ≤ d) (h : AbsoluteInputs d) (hg : WindowCount d)
    (u : Point d → ℝ) (hu : Harmonic u) (B : ℝ) (hc : SmallUpperNorm u B) :
    ∃ c, Fixed u c := by
  have ht : SmallExponentialNorm u := by
    intro ε hε
    obtain ⟨C,N,hN⟩ := hc
    obtain ⟨M,hM⟩ := zeroType_const (d:=d) B ε hε
    refine ⟨C,N+M,fun R hR => le_trans (card_le_card ?_) (hN R (by omega))⟩
    intro x hx
    obtain ⟨hb,ht⟩ := mem_filter.mp hx
    have he := hM R (by omega) x hb
    rw [Real.norm_eq_abs] at he
    exact mem_filter.mpr ⟨hb,((le_abs_self B).trans he).trans_lt ht⟩
  have hl : SmallLowerSet u (-B) := CriticalCount.mono hc (fun _ _ ht => real_of_norm ht)
  have hs := small_type (packing_input h.packing) (power_input h.power) hu ht
  obtain ⟨n,c,hn,hk⟩ := fixed_background (by omega) (bank_nonempty hd) hu hs
    (gaussian_of_windows hd hg) hl
  have ha := h.amplification _ _ hn (hu.sub (harmonic_const c)) hk (ht.sub (zeroType_const c))
  exact ⟨c,(background_of_amplification hu ht (harmonic_const c) (zeroType_const c) ha).2.2⟩

theorem fixed_abs_real (hd : 3 ≤ d) (h : AbsoluteInputs (EvenReduction d))
    (hg : WindowCount (EvenReduction d)) {u : Point d → ℝ} (hu : Harmonic u) (B : ℝ) :
    SmallUpperNorm u B ↔ ∃! c, ‖c‖ ≤ B ∧ Fixed u c := by
  constructor
  · intro hc
    suffices ∃ c, Fixed u c by
      obtain ⟨c,hf⟩ := this
      exact ⟨c,⟨(fixed_constant_criterion hd hf B).mp hc,hf⟩,
        fun _ hc' => Fixed.unique hd hc'.2 hf⟩
    unfold EvenReduction at h hg
    split at h <;> rename_i he
    · rw [if_pos he] at hg
      exact h.fixed hd hg u hu B hc
    rw [if_neg he] at hg
    have ho : Odd d := Nat.not_even_iff_odd.mp he
    obtain ⟨c,hs⟩ := h.fixed (by omega) hg (up u) ((harmonic_up_iff u).mpr hu) B
      (lift_count ho (p:=fun _ x => B < ‖u x‖) hc)
    exact ⟨c,sparse_up_to_down hd ho hs⟩
  rintro ⟨_,⟨hc,hf⟩,_⟩
  exact (fixed_constant_criterion hd hf B).mpr hc

theorem fixed_abs_complex (hd : 3 ≤ d) (h : AbsoluteInputs (EvenReduction d))
    (hg : WindowCount (EvenReduction d)) {u : Point d → ℂ} (hu : Harmonic u) (B : ℝ) :
    SmallUpperNorm u B ↔ ∃! c, ‖c‖ ≤ B ∧ Fixed u c := by
  constructor
  · intro hc
    have h₁ : SmallUpperNorm (fun x => (u x).re) B :=
      CriticalCount.mono hc (fun _ _ ht => ht.trans_le (Complex.abs_re_le_norm _))
    have h₂ : SmallUpperNorm (fun x => (u x).im) B :=
      CriticalCount.mono hc (fun _ _ ht => ht.trans_le (Complex.abs_im_le_norm _))
    obtain ⟨a,⟨_,ha⟩,_⟩ := (fixed_abs_real hd h hg (harmonic_map Complex.reCLM hu) B).mp h₁
    obtain ⟨b,⟨_,hb⟩,_⟩ := (fixed_abs_real hd h hg (harmonic_map Complex.imCLM hu) B).mp h₂
    let c : ℂ := ⟨a,b⟩
    have hf : Fixed u c := ⟨hu.sub (harmonic_const _),supported_cplx ha.2 hb.2⟩
    exact ⟨c,⟨(fixed_constant_criterion hd hf B).mp hc,hf⟩,
      fun _ hc' => Fixed.unique hd hc'.2 hf⟩
  rintro ⟨_,⟨hc,hf⟩,_⟩
  exact (fixed_constant_criterion hd hf B).mpr hc

end CriticalLattice.Filtering
