import CriticalLattice.Reduction

noncomputable section
namespace CriticalLattice
open Finset
open scoped Classical
variable {d : ℕ}

theorem harmonic_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {u : Point d → E} (hu : Harmonic u) : Harmonic (fun x => L (u x)) := by
  intro x
  simpa only [map_sum,map_add,map_smul] using congrArg L (hu x)

theorem harmonic_cplx {u : Point d → ℂ}
    (hr : Harmonic (fun x => (u x).re)) (hi : Harmonic (fun x => (u x).im)) :
    Harmonic u := by
  intro x
  apply Complex.ext
  · simpa only [Complex.smul_re,Complex.re_sum,Complex.add_re] using hr x
  · simpa only [Complex.smul_im,Complex.im_sum,Complex.add_im] using hi x

theorem supported_cplx {u : Point d → ℂ}
    (hr : PlaneSupported (fun x => (u x).re)) (hi : PlaneSupported (fun x => (u x).im)) :
    PlaneSupported u := by
  obtain ⟨ps,hps⟩ := hr
  obtain ⟨qs,hqs⟩ := hi
  refine ⟨ps ∪ qs,fun x hx => ?_⟩
  by_cases hr : (u x).re = 0
  · have hi : (u x).im ≠ 0 := fun h => hx (Complex.ext hr h)
    obtain ⟨P,hP,h⟩ := hqs x hi
    exact ⟨P,mem_union_right _ hP,h⟩
  obtain ⟨P,hP,h⟩ := hps x hr
  exact ⟨P,mem_union_left _ hP,h⟩

theorem zeroType_cplx {u : Point d → ℂ}
    (hr : ZeroType (fun x => (u x).re)) (hi : ZeroType (fun x => (u x).im)) :
    ZeroType u := by
  intro ε hε
  obtain ⟨A,hA⟩ := hr (ε/2) (by positivity)
  obtain ⟨B,hB⟩ := hi (ε/2) (by positivity)
  obtain ⟨C,hC⟩ := exists_nat_gt (1/(ε/2))
  refine ⟨A+B+C, fun R hR x hx => ?_⟩
  let t := ε/2 * R
  have h₁ : 1 < (R:ℝ)*(ε/2) :=
    (div_lt_iff₀ (by positivity : 0 < ε/2)).mp (hC.trans_le (Nat.cast_le.mpr (by omega)))
  have h₂ : 2 ≤ Real.exp t := by
    unfold t
    linarith [Real.add_one_le_exp (ε/2*R)]
  calc
    ‖u x‖ ≤ ‖(u x).re‖ + ‖(u x).im‖ := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ Real.exp t + Real.exp t := add_le_add (hA R (by omega) x hx) (hB R (by omega) x hx)
    _ ≤ Real.exp t * Real.exp t := by
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_right h₂ (Real.exp_pos t).le
    _ = Real.exp (ε*R) := by rw [← Real.exp_add]; congr 1; unfold t; ring

lemma real_of_norm {x B : ℝ} (hx : x < -B) : B < ‖x‖ := by
  exact (show B < -x by linarith).trans_le
    (neg_le_abs x)

lemma fixed_real_abs (hd : 3 ≤ d) (h : RealFixedForward (EvenReduction d))
    {u : Point d → ℝ} (hu : Harmonic u) (B : ℝ) :
    SmallUpperNorm u B ↔ ∃! c, ‖c‖ ≤ B ∧ Fixed u c := by
  constructor
  · intro hc
    have h₁ : SmallLowerSet u (-B) :=
      CriticalCount.mono hc (fun _ _ h => real_of_norm h)
    obtain ⟨c,_,hf⟩ := fixed_reduce hd h u (-B) hu h₁
    exact ⟨c,⟨(fixed_constant_criterion hd hf B).mp hc,hf⟩,
      fun _ ha => Fixed.unique hd ha.2 hf⟩
  rintro ⟨_,⟨hc,hf⟩,_⟩
  exact (fixed_constant_criterion hd hf B).mpr hc

lemma moving_real_abs (hd : 3 ≤ d) (h : RealMovingForward (EvenReduction d))
    {u : Point d → ℝ} (hu : Harmonic u) :
    SmallExponentialNorm u ↔ ∃! w, Background u w := by
  constructor
  · intro hc
    apply (moving_real hd h hu).mp
    exact fun ε hε => CriticalCount.mono (hc ε hε) fun _ _ ht => real_of_norm ht
  rintro ⟨_,hw,_⟩
  exact hw.norm_bound hd

theorem fixed_complex (hd : 3 ≤ d) (h : RealFixedForward (EvenReduction d))
    {u : Point d → ℂ} (hu : Harmonic u) (B : ℝ) :
    SmallUpperNorm u B ↔ ∃! c, ‖c‖ ≤ B ∧ Fixed u c := by
  constructor
  · intro hc
    have h₁ : SmallLowerSet (fun x => (u x).re) (-B) :=
      CriticalCount.mono hc (fun _ _ ht => (real_of_norm ht).trans_le (Complex.abs_re_le_norm _))
    have h₂ : SmallLowerSet (fun x => (u x).im) (-B) :=
      CriticalCount.mono hc (fun _ _ ht => (real_of_norm ht).trans_le (Complex.abs_im_le_norm _))
    obtain ⟨a,_,ha⟩ := fixed_reduce hd h _ _ (harmonic_map Complex.reCLM hu) h₁
    obtain ⟨b,_,hb⟩ := fixed_reduce hd h _ _ (harmonic_map Complex.imCLM hu) h₂
    let c : ℂ := ⟨a,b⟩
    have hf : Fixed u c := ⟨hu.sub (harmonic_const _),supported_cplx ha.2 hb.2⟩
    exact ⟨c,⟨(fixed_constant_criterion hd hf B).mp hc,hf⟩,
      fun _ hc' => Fixed.unique hd hc'.2 hf⟩
  rintro ⟨_,⟨hc,hf⟩,_⟩
  exact (fixed_constant_criterion hd hf B).mpr hc

theorem moving_complex (hd : 3 ≤ d) (h : RealMovingForward (EvenReduction d))
    {u : Point d → ℂ} (hu : Harmonic u) :
    SmallExponentialNorm u ↔ ∃! w, Background u w := by
  constructor
  · intro hc
    have h₁ : SmallExponentialLower (fun x => (u x).re) :=
      fun ε hε => CriticalCount.mono (hc ε hε)
        (fun _ _ ht => (real_of_norm ht).trans_le (Complex.abs_re_le_norm _))
    have h₂ : SmallExponentialLower (fun x => (u x).im) :=
      fun ε hε => CriticalCount.mono (hc ε hε)
        (fun _ _ ht => (real_of_norm ht).trans_le (Complex.abs_im_le_norm _))
    obtain ⟨a,ha⟩ := moving_reduce hd h _ (harmonic_map Complex.reCLM hu) h₁
    obtain ⟨b,hb⟩ := moving_reduce hd h _ (harmonic_map Complex.imCLM hu) h₂
    let w : Point d → ℂ := fun x => ⟨a x,b x⟩
    have hw : Harmonic w := harmonic_cplx ha.1 hb.1
    have hh : Background u w :=
      ⟨hw,zeroType_cplx ha.2.1 hb.2.1,hu.sub hw,supported_cplx ha.2.2.2 hb.2.2.2⟩
    exact ⟨w,hh,fun _ ha' => Background.unique hd ha' hh⟩
  rintro ⟨_,hw,_⟩
  exact hw.norm_bound hd

end CriticalLattice
