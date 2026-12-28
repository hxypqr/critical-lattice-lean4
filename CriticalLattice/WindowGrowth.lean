import CriticalLattice.WindowFlux

/-!
# A quantitative alternative to the initial Gaussian growth argument

At the critical count scale, the exponent obtained by disjoint annuli is
(d - K)/(d - 1). No random-walk or Fourier estimates enter this result.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace CriticalLattice.Filtering.Window
variable {d : ℕ} {v : Point d → ℝ} {n h L r R : ℕ}

theorem flow_pos (hv : Subsolution v) (hn : ∃ x, v x ≠ v 0) :
    ∃ r, 0 < flow v r := by
  by_contra! h
  have ha (x : Point d) (i : Fin d) : v (x+axis i) = v x ∧ v (x-axis i) = v x := by
    obtain ⟨r,hr⟩ := box_exhaust x
    obtain ⟨hp,hm⟩ := hv.pos_flow hr i
    constructor
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hp.trans (h r)) (sq_nonneg _)))
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hm.trans (h r)) (sq_nonneg _)))
  obtain ⟨x,hx⟩ := hn
  apply hx
  obtain ⟨n,hw⟩ := Walk.exists_walk x
  clear hx
  induction hw with
  | nil => rfl
  | step hw i ih => exact (ha _ _).1.trans ih
  | back hw i ih => exact (ha _ _).2.trans ih
  | wait hw ih => exact ih

theorem loss_flow_pos {u : Point d → ℝ} (hu : Harmonic u)
    (hn : ∃ x, u x < 0) (hf : ∃ x, u x ≠ u 0) : ∃ r, 0 < flow (loss u) r := by
  apply flow_pos (loss_sub hu)
  by_contra! h
  obtain ⟨x,hx⟩ := hn
  have hpos : 0 < loss u 0 := (h x) ▸ (lt_max_of_lt_right (neg_pos.mpr hx))
  have he (z : Point d) : loss u 0 = -u z := by
    have hp : 0 < loss u z := (h z).symm ▸ hpos
    rw [← h z]
    unfold loss at *
    exact max_eq_right (le_of_lt ((lt_max_iff.mp hp).resolve_left (lt_irrefl _)))
  obtain ⟨y,hy⟩ := hf
  exact hy (neg_injective ((he y).symm.trans (he 0)))

theorem flow_upper {u : Point d → ℝ} {M : ℝ}
    (hb : ∀ x ∈ box d (R+1), |u x| ≤ M) :
    flow (loss u) R ≤ (2*d*(2*(R:ℝ)+1)^d) * M^2 := by
  have hc : (2*d*(2*(R:ℝ)+1)^d) * M^2 =
      ∑ _x ∈ box d R, ∑ _i : Fin d, (M^2 + M^2) := by simp; ring
  rw [hc]
  refine sum_le_sum fun x hx => sum_le_sum fun i _ => ?_
  have ha (z : Point d) (hz : z ∈ box d 1) :
      loss u (x+z)^2 - loss u x ^ 2 ≤ M^2 := by
    have hm := hb (x+z) (add_box hx hz)
    have hl : loss u (x+z) ≤ M := max_le ((abs_nonneg _).trans hm) ((neg_le_abs _).trans hm)
    exact (sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ (le_max_left _ _) hl _)
  exact add_le_add (ha _ (by simpa using (Walk.nil.step i).in_box))
    (by simpa [sub_eq_add_neg] using (ha _ (by simpa using (Walk.nil.back i).in_box :
      -axis i ∈ box d 1)))

theorem scale_parameters (hd : 3 ≤ d) (C r : ℕ) :
    ∃ B L : ℕ, 0 < B ∧ 0 < L ∧ ∀ t : ℕ, 1 ≤ t →
      r + 2*t^(d-K d)*(stride d*(L*t^(K d-1))) ≤ B*t^(d-1) ∧
      2*(C*(B*t^(d-1))^K d) ≤ t^(d-K d)*(L*t^(K d-1))^d := by
  have hk := K_lt hd
  have hk₁ : 1 ≤ K d := by unfold K; omega
  let a := r + 2*stride d+1
  let L := 2*C*a^K d+1
  have hL : 0 < L := by unfold L; omega
  refine ⟨a*L,L,by unfold a; positivity,hL,fun t ht => ?_⟩
  constructor
  · have hp : t^(d-K d)*t^(K d-1) = t^(d-1) := by rw [← pow_add];congr 1;omega
    have he : 2*t^(d-K d)*(stride d*(L*t^(K d-1))) =
        2*stride d*L*t^(d-1) := by rw [← hp]; ring
    rw [he]
    have hr : r ≤ r*L*t^(d-1) := (Nat.le_mul_of_pos_right _ hL).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
    unfold a
    rw [add_mul,add_mul,add_mul,add_mul]
    omega
  · have hpow : 2*C*a^K d*L^K d ≤ L^d := by
      exact (Nat.mul_le_mul_right _ (show 2*C*a^K d ≤ L by unfold L;omega)).trans
        ((pow_succ' L (K d)).ge.trans (Nat.pow_le_pow_right hL hk))
    have he : (d-1)*K d = d-K d+(K d-1)*d := by
      rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul,mul_comm (K d) d]
      have h₁ := Nat.mul_le_mul_left d hk₁
      rw [mul_one] at h₁
      omega
    rw [mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul,he,pow_add]
    exact le_trans (le_of_eq (by ring : _ = (2*C*a^K d*L^K d)*(t^(d-K d)*t^((K d-1)*d))))
      ((Nat.mul_le_mul_right _ hpow).trans_eq (by ring))

def size (u : Point d → ℝ) (R : ℕ) : ℝ :=
  (insert 1 ((box d R).image fun x => |u x|)).max' (insert_nonempty _ _)

def height (u : Point d → ℝ) (R : ℕ) : ℝ := log (size u R)

theorem size_one (u : Point d → ℝ) (R) : 1 ≤ size u R :=
  le_max' _ _ (mem_insert_self _ _)

theorem le_size {u : Point d → ℝ} {x : Point d} (hx : x ∈ box d R) : |u x| ≤ size u R :=
  le_max' (insert 1 ((box d R).image fun z => |u z|)) _ (mem_insert_of_mem (mem_image_of_mem (fun z => |u z|) hx))

theorem size_le {u : Point d → ℝ} {M : ℝ} (h : 1 ≤ M)
    (hb : ∀ x ∈ box d R, |u x| ≤ M) : size u R ≤ M := by
  unfold size
  apply max'_le
  intro y hy
  rcases mem_insert.mp hy with rfl|hy
  · exact h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact hb _ hx

theorem height_mono (u : Point d → ℝ) (hr : r ≤ R) : height u r ≤ height u R :=
  log_le_log (zero_lt_one.trans_le (size_one _ _))
    (size_le (size_one _ _) (fun _ hx => le_size (box_mono hr hx)))

theorem height_nonneg (u : Point d → ℝ) (R) : 0 ≤ height u R := log_nonneg (size_one _ _)

theorem height_bound {u : Point d → ℝ} {H : ℝ} (hH : 0 ≤ H)
    (hb : ∀ x ∈ box d R, |u x| ≤ exp H) : height u R ≤ H :=
  (log_le_log (zero_lt_one.trans_le (size_one _ _)) (size_le (one_le_exp hH) hb)).trans_eq
    (log_exp _)

theorem count_loss {u : Point d → ℝ} (R : ℕ) :
    count (loss u) R = ((box d R).filter fun x => u x < 0).card := by
  unfold count
  congr 1
  ext x
  simp only [mem_filter,loss]
  by_cases h : u x < 0
  · simp [max_eq_right (neg_pos.mpr h).le,(neg_pos.mpr h).ne',h]
  · simp [max_eq_left (neg_nonpos.mpr (le_of_not_gt h)),h]

/-- Lower bound for the flux at polynomially spaced radii. -/
theorem growth_raw (hd : 3 ≤ d) {u : Point d → ℝ} (hu : Harmonic u)
    (hc : SmallLowerSet u 0) (hn : ∃ x, u x < 0) (hf : ∃ x, u x ≠ u 0) :
    ∃ B N : ℕ, ∃ m : ℝ, 0 < B ∧ 0 < m ∧ ∀ t ≥ N,
      (2:ℝ)^(t^(d-K d)) * m ≤
        2*d*(2*((B*t^(d-1):ℕ):ℝ)+1)^d * size u (B*t^(d-1)+1)^2 := by
  obtain ⟨C,R₀,hC⟩ := hc
  obtain ⟨r,hr⟩ := loss_flow_pos hu hn hf
  obtain ⟨B,L,hB,hL,hs⟩ := scale_parameters hd C r
  refine ⟨B,R₀+1,_,hB,hr,fun t ht => ?_⟩
  obtain ⟨h₁,h₂⟩ := hs t (by omega)
  have hlo : R₀ ≤ B*t^(d-1) :=
    le_trans (show R₀ ≤ t by omega) ((Nat.le_self_pow (by omega : d-1 ≠ 0) t).trans
      (Nat.le_mul_of_pos_left _ hB))
  have ht' : 0 < t := by omega
  refine (many_doublings (by omega) (loss_sub hu) (by positivity) h₁ ?_).trans
    (flow_upper (fun x hx => le_size hx))
  rw [count_loss]
  exact (Nat.mul_le_mul_left 2 (hC _ hlo)).trans h₂

private theorem take_logs {m : ℝ} {B : ℕ} {u : Point d → ℝ}
    (hd : 3 ≤ d) (hm : 0 < m) (ht : 1 ≤ n)
    (h : (2:ℝ)^(n^(d-K d))*m ≤
      2*d*(2*((B*n^(d-1):ℕ):ℝ)+1)^d * size u (B*n^(d-1)+1)^2) :
    (n:ℝ)^(d-K d) * log 2 + log m ≤ log (2*d) +
      (d:ℝ) * (log (2*B+1) + ((d-1:ℕ):ℝ)*log n) + 2 * height u (B*n^(d-1)+1) := by
  have hd' : 0 < d := by omega
  have hs := zero_lt_one.trans_le (size_one u (B*n^(d-1)+1))
  have he := log_le_log (by positivity) h
  rw [log_mul (by positivity) hm.ne',log_pow,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow, log_pow] at he
  push_cast only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at he
  have hn : (1:ℝ) ≤ (n:ℝ)^(d-1) := one_le_pow₀ (by exact_mod_cast ht)
  have hl := log_le_log (show 0 < 2*((B:ℝ)*(n:ℝ)^(d-1))+1 by positivity)
    (show 2*((B:ℝ)*(n:ℝ)^(d-1))+1 ≤ (2*(B:ℝ)+1)*(n:ℝ)^(d-1) by linarith only [hn])
  rw [log_mul (by positivity) (by positivity),log_pow] at hl
  exact he.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))) le_rfl)

/-- In particular, polynomial growth of the negative part is impossible.
The time scale is integral, avoiding rounding real powers of radii. -/
theorem growth (hd : 3 ≤ d) {u : Point d → ℝ} (hu : Harmonic u)
    (hc : SmallLowerSet u 0) (hn : ∃ x, u x < 0) (hf : ∃ x, u x ≠ u 0) :
    ∃ B N : ℕ, 0 < B ∧ ∀ t ≥ N, (t:ℝ)^(d-K d) ≤ height u (B*t^(d-1)) := by
  obtain ⟨B,N,m,hB,hm,hr⟩ := growth_raw hd hu hc hn hf
  have h2 : 0 < log 2 := log_pos (by norm_num)
  let D : ℝ := (d:ℝ) * ((d-1:ℕ):ℝ)
  have hD : 0 ≤ D := by unfold D; positivity
  obtain ⟨W,hW⟩ := exists_nat_gt ((D+3)/log 2)
  have hW' : 0 < W := by
    exact_mod_cast (show 0 < (W:ℝ) from lt_trans (by positivity) hW)
  have hs : 0 < d-K d := Nat.sub_pos_of_lt (K_lt hd)
  have HW : D+3 ≤ (W:ℝ)^(d-K d)*log 2 := by
    refine ((div_lt_iff₀ h2).mp hW).le.trans (mul_le_mul_of_nonneg_right ?_ h2.le)
    exact_mod_cast Nat.le_self_pow hs.ne' W
  obtain ⟨M,hM⟩ := exists_nat_gt
    (log (2*(d:ℝ)) + d * log (2*(B:ℝ)+1) + D*log W - log m)
  refine ⟨B*W^(d-1)+1,N+M+1,by positivity,fun t ht => ?_⟩
  have ht' : 0 < t := by omega
  have hn : t ≤ W*t := Nat.le_mul_of_pos_left _ hW'
  have hlog := take_logs hd hm (show 1 ≤ W*t by omega) (hr (W*t) (by omega))
  rw [Nat.cast_mul,mul_pow,log_mul (by positivity : (W:ℝ) ≠ 0) (by positivity)] at hlog
  have ht₁ : 1 ≤ t^(d-1) := one_le_pow₀ ht'
  have hle : B*(W*t)^(d-1)+1 ≤ (B*W^(d-1)+1)*t^(d-1) := by
    rw [mul_pow,add_mul,one_mul,mul_assoc]
    omega
  refine le_trans ?_ (height_mono _ hle)
  have hmt : (M:ℝ) ≤ t := by exact_mod_cast (show M ≤ t by omega)
  have ht₂ : (t:ℝ) ≤ (t:ℝ)^(d-K d) := by exact_mod_cast Nat.le_self_pow hs.ne' t
  have hlt : log (t:ℝ) ≤ (t:ℝ)^(d-K d) :=
    ((log_le_sub_one_of_pos (by positivity : 0 < (t:ℝ))).trans (sub_le_self _ zero_le_one)).trans ht₂
  have hw := mul_le_mul_of_nonneg_right HW (by positivity : 0 ≤ (t:ℝ)^(d-K d))
  have hl := mul_le_mul_of_nonneg_left hlt hD
  unfold D at hM hw hl
  linarith only [hw,hlog,hM,hmt,ht₂,hl]

/-- For every sufficiently large radius, the logarithmic height is at least
a positive constant times the radius raised to (d-K)/(d-1). -/
theorem power_growth (hd : 3 ≤ d) {u : Point d → ℝ} (hu : Harmonic u)
    (hc : SmallLowerSet u 0) (hn : ∃ x, u x < 0) (hf : ∃ x, u x ≠ u 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ R ≥ N,
      (R:ℝ)^(d-K d) ≤ C * height u R ^ (d-1) := by
  obtain ⟨B,N,hB,hg⟩ := growth hd hu hc hn hf
  refine ⟨((B:ℝ)*2^(d-1))^(d-K d),by positivity,B*(N+1)^(d-1),fun R hR => ?_⟩
  let S := (range (R+1)).filter fun t => B*t^(d-1) ≤ R
  have hs (t : ℕ) (ht : B*t^(d-1) ≤ R) : t ∈ S :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_self_pow (by omega : d-1 ≠ 0) t).trans
        ((Nat.le_mul_of_pos_left _ hB).trans ht))), ht⟩
  let t := S.max' ⟨_,hs _ hR⟩
  have ht : t ∈ S := S.max'_mem _
  have ht₁ : N+1 ≤ t := le_max' _ _ (hs _ hR)
  have hle : R < B*(t+1)^(d-1) := by
    by_contra! h
    exact Nat.not_succ_le_self _ (le_max' S _ (hs _ h))
  have hle' : R ≤ B*2^(d-1)*t^(d-1) := by
    rw [mul_assoc,← mul_pow]
    exact hle.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hsize : (R:ℝ) ≤ B*2^(d-1)*(t:ℝ)^(d-1) := by exact_mod_cast hle'
  have hlo := (hg t (by omega)).trans (height_mono _ (mem_filter.mp ht).2)
  exact (pow_le_pow_left₀ (Nat.cast_nonneg R) hsize (d-K d)).trans (by
    rw [mul_pow,← pow_mul,mul_comm (d-1) (d-K d),pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlo _) (by positivity))

end CriticalLattice.Filtering.Window
