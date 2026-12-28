import CriticalLattice.WindowGrowth

/-!
# Choosing regular scales in Section 9

The estimates are quantitative for the exact maximum. They use only
monotonicity, the power lower bound and the subexponential upper bound.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace CriticalLattice.Filtering.Window
variable {d : ℕ} {v : Point d → ℝ} {n h L r R : ℕ}


variable {u : Point d → ℝ}

theorem height_small (hz : ZeroType u) (a : ℝ) (ha : 0 < a) :
    ∃ N : ℕ, ∀ R ≥ N, height u R ≤ a*R := by
  obtain ⟨N,hN⟩ := hz a ha
  refine ⟨N,fun R hR => height_bound (by positivity) ?_⟩
  exact fun x hx => by simpa only [Real.norm_eq_abs] using hN R hR x hx

private theorem iteration {f : ℕ → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ R ≥ r, f (2*R) ≤ a*f R) (n : ℕ) :
    f (2^n*r) ≤ a^n*f r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
    exact (h _ (Nat.le_mul_of_pos_left _ (by positivity))).trans
      (mul_le_mul_of_nonneg_left ih ha)

private theorem rise {f : ℕ → ℝ} {C : ℝ} (hc : 0 < C) (hr : 0 < r)
    (h : ∀ R ≥ r, (R:ℝ) ≤ C*f R) : ∃ R ≥ r, (3/2:ℝ)*f R ≤ f (2*R) := by
  by_contra! hbad
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C*f r/(r:ℝ)) (by norm_num : (1:ℝ) < 2/(3/2))
  rw [div_pow,div_lt_div_iff₀ (by positivity) (by positivity)] at hn
  have hi := iteration (by norm_num : (0:ℝ) ≤ 3/2)
    (fun R hR => (hbad R hR).le) n
  have hs := (h _ (Nat.le_mul_of_pos_left r (show 0 < (2:ℕ)^n by positivity))).trans
    (mul_le_mul_of_nonneg_left hi hc.le)
  push_cast at hs
  exact hn.not_ge (hs.trans_eq (by ring))

private theorem brake {a : ℝ} (ha : a ≤ 4) (hr : 0 < r)
    (hpos : 0 < height u r) (hh : a * height u r ≤ height u (2*r))
    (h : ∀ R ≥ r, height u R ≤ R) :
    ∃ R ≥ r, a * height u R ≤ height u (2*R) ∧ height u (4*R) ≤ 4 * height u (2*R) := by
  by_contra! bad
  have hi (n : ℕ) :
      a*height u (2^n*r) ≤ height u (2*(2^n*r)) ∧
      (4:ℝ)^n*height u (2*r) ≤ height u (2*(2^n*r)) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      have he := bad _ (Nat.le_mul_of_pos_left r (by positivity)) ih.1
      rw [show 4*(2^n*r) = 2*(2*(2^n*r)) by ring] at he
      rw [pow_succ',mul_assoc,pow_succ',mul_assoc (4:ℝ)]
      exact ⟨(mul_le_mul_of_nonneg_right ha (height_nonneg _ _)).trans he.le,
        (mul_le_mul_of_nonneg_left ih.2 (by norm_num : (0:ℝ) ≤ 4)).trans he.le⟩
  have hp := hpos.trans_le (height_mono u (show r ≤ 2*r by omega))
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*r/height u (2*r)) (by norm_num : (1:ℝ) < 4/2)
  rw [div_pow,div_lt_div_iff₀ hp (by positivity)] at hn
  have hle : r ≤ 2*(2^n*r) := (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2:ℕ)^n)).trans
    (Nat.le_mul_of_pos_left _ (by decide))
  have hs := (hi n).2.trans (h _ hle)
  push_cast at hs
  linarith only [hn,hs]

theorem regular (hd : 3 ≤ d) (hu : Harmonic u) (hz : ZeroType u)
    (hc : SmallLowerSet u 0) (hn : ∃ x, u x < 0) (hf : ∃ x, u x ≠ u 0) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ N : ℕ, ∃ R ≥ N, 0 < height u R ∧
      height u R ≤ (1-γ)*height u (2*R) ∧ height u (4*R) ≤ 4*height u (2*R) := by
  let D := d-1
  have hD : 0 < D := by unfold D;omega
  let a := exp (log (3/2) / D)
  have ha : 1 < a := one_lt_exp_iff.mpr
    (div_pos (log_pos (by norm_num)) (by positivity))
  have he : a^D = 3/2 := by
    unfold a
    rw [← exp_nat_mul,mul_div_cancel₀ _ (by positivity : (D:ℝ) ≠ 0),exp_log (by norm_num)]
  have hle : a ≤ 4 := by
    have h' := pow_le_pow_right₀ ha.le hD
    rw [pow_one,he] at h'
    linarith
  have ha₀ := zero_lt_one.trans ha
  refine ⟨1 - 1/a,sub_pos.mpr ((div_lt_one ha₀).mpr ha),
    sub_lt_self _ (by positivity),fun N => ?_⟩
  obtain ⟨C,hC,L,hL⟩ := power_growth hd hu hc hn hf
  obtain ⟨M,hM⟩ := height_small hz 1 zero_lt_one
  let r := L+M+N+1
  have hr : 0 < r := by unfold r;omega
  have hs (R : ℕ) (hR : r ≤ R) : (R:ℝ) ≤ C * height u R ^ D := by
    apply le_trans _ (hL R (by unfold r at *;omega))
    exact_mod_cast Nat.le_self_pow (Nat.sub_pos_of_lt (K_lt hd)).ne' R
  obtain ⟨R,hR,hjump⟩ := rise hC hr hs
  have hp : 0 < height u R := by
    by_contra! h
    have heq := le_antisymm h (height_nonneg _ _)
    have h' := hs R hR
    rw [heq,zero_pow hD.ne',mul_zero] at h'
    exact (show (0:ℝ) < R by exact_mod_cast (hr.trans_le hR)).not_ge h'
  have hj : a*height u R ≤ height u (2*R) := by
    by_contra! h
    have h' := pow_lt_pow_left₀ h (height_nonneg _ _) hD.ne'
    rw [mul_pow,he] at h'
    exact hjump.not_gt h'
  obtain ⟨S,hS,h₁,h₂⟩ := brake hle (hr.trans_le hR) hp hj
    (fun T hT => by simpa using hM T (by unfold r at *;omega))
  refine ⟨S,by unfold r at *;omega,hp.trans_le (height_mono _ hS),?_,h₂⟩
  rw [sub_sub_cancel,one_div,le_inv_mul_iff₀ ha₀]
  exact h₁

theorem log_absorb (hd : 3 ≤ d) (hu : Harmonic u)
    (hc : SmallLowerSet u 0) (hn : ∃ x, u x < 0) (hf : ∃ x, u x ≠ u 0)
    (C : ℝ) (hC : 0 < C) :
    ∃ N : ℕ, ∀ R ≥ N, C*log (4*(R:ℝ)+1) ≤ height u R := by
  obtain ⟨B,N,hB,hg⟩ := growth hd hu hc hn hf
  let a := 2*(d-1)
  have ha : 0 < a := by unfold a;omega
  let w := log (4*(B:ℝ)+1)
  have hw : 0 ≤ w := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) B])
  obtain ⟨M,hM⟩ := exists_nat_gt (C*(w+a))
  refine ⟨B*(N+M+1)^a,fun R hR => ?_⟩
  let S := (range (R+1)).filter fun t => B*t^a ≤ R
  have hs (t : ℕ) (ht : B*t^a ≤ R) : t ∈ S :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_self_pow ha.ne' t).trans ((Nat.le_mul_of_pos_left _ hB).trans ht))), ht⟩
  let t := S.max' ⟨_,hs _ hR⟩
  have ht : t ∈ S := S.max'_mem _
  have ht₁ : N+M+1 ≤ t := le_max' _ _ (hs _ hR)
  have hle : R < B*(t+1)^a := by
    by_contra! h
    exact Nat.not_succ_le_self _ (le_max' S _ (hs _ h))
  have hl : (R:ℝ) < B*((t:ℝ)+1)^a := by exact_mod_cast hle
  have h₁ : (1:ℝ) ≤ ((t:ℝ)+1)^a := one_le_pow₀ (by simp)
  have hi := log_le_log (show 0 < 4*(R:ℝ)+1 by positivity)
    (show 4*(R:ℝ)+1 ≤ (4*(B:ℝ)+1)*((t:ℝ)+1)^a by linarith only [hl,h₁])
  rw [log_mul (by positivity) (by positivity),log_pow] at hi
  have hlog : log ((t:ℝ)+1) ≤ t := by
    simpa using log_le_sub_one_of_pos (by positivity : 0 < (t:ℝ)+1)
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hm : C*(w+a) ≤ t := hM.le.trans (Nat.cast_le.mpr (by omega))
  have hlt : log (4*(R:ℝ)+1) ≤ (w+a)*t := by
    apply hi.trans
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right hw ht')
      (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
  have hs' : t ≤ t^2 := Nat.le_self_pow (by norm_num) _
  have hb : B*(t^2)^(d-1) ≤ R := by
    rw [← pow_mul]
    exact (mem_filter.mp ht).2
  refine (mul_le_mul_of_nonneg_left hlt hC.le).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hm (by positivity : (0:ℝ) ≤ t)).trans ?_
  refine le_trans ?_ ((hg (t^2) (by omega)).trans (height_mono _ hb))
  rw [← sq]
  exact_mod_cast Nat.le_self_pow (Nat.sub_pos_of_lt (K_lt hd)).ne' (t^2)

end CriticalLattice.Filtering.Window
