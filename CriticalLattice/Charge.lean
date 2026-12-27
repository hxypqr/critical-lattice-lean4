import CriticalLattice.FiniteTest

/-! Charging disjoint boxes to sparse large values. The separation and
annihilation statements are the remaining geometric inputs here. -/
noncomputable section
open Finset Real
open scoped Classical
namespace CriticalLattice.Filtering

variable {d : ℕ}

def tile (h : ℕ) (z : Point d) := (box d h).image (fun y => y+z)

/-- Separated large values, in the form used for radius h tiles.
Apply Section 6 with spacing 3h and absorb 3^K into B. -/
def Separated (d : ℕ) : Prop :=
  ∃ (B : ℕ) (C : ℝ), 0 < B ∧ 0 < C ∧
  ∀ (v : Point d → ℝ), Harmonic v → ∀ x, v x ≠ 0 →
  ∀ (N h : ℕ), 0 < h → 3*h ≤ N →
    ∃ S : Finset (Point d), (↑S : Set (Point d)).PairwiseDisjoint (tile h) ∧
      N ^ K d ≤ B * h^K d * S.card ∧
      ∀ z ∈ S, z-x ∈ box d N ∧ exp (-C*N) * |v x| < |v z|

theorem charge {B A N h R : ℕ} (u : Point d → ℝ) (S : Finset (Point d)) (T : ℝ)
    (hd : (↑S : Set (Point d)).PairwiseDisjoint (tile h))
    (hc : N ^ K d ≤ B * h^K d * S.card)
    (hs : ∀ z ∈ S, tile h z ⊆ box d R)
    (hu : B * (Exc R u T).card < A * N^K d) :
    ∃ z ∈ S, (Exc h (fun y => u (y+z)) T).card ≤ A * h^K d := by
  by_contra! hf
  let T' (z : Point d) := (Exc h (fun y => u (y+z)) T).image (fun y => y+z)
  have incl (z) : T' z ⊆ tile h z := image_mono (fun y => y+z) (filter_subset _ _)
  have hd' : (↑S : Set (Point d)).PairwiseDisjoint T' :=
    fun z hz w hw hne => Disjoint.mono (incl z) (incl w) (hd hz hw hne)
  have ht : S.biUnion T' ⊆ Exc R u T := by
    intro y hy
    obtain ⟨z,hz,hy⟩ := mem_biUnion.mp hy
    refine mem_filter.mpr ⟨hs z hz (incl z hy),?_⟩
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hw).2
  have hh : S.card*(A*h^K d) ≤ (Exc R u T).card := by
    refine le_trans ?_ (card_le_card ht)
    rw [card_biUnion hd',← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro z hz
    unfold T'
    rw [card_image_of_injective _ (fun _ _ h => add_right_cancel h)]
    exact (hf z hz).le
  apply hu.not_ge
  exact (Nat.mul_le_mul_left A hc).trans ((le_of_eq (by ring)).trans (Nat.mul_le_mul_left B hh))

theorem charge_input {B U k N : ℕ} {T : ℝ} {u : Point d → ℝ} (hN : 0 < N)
    (h : (Exc ((2*k+2)*N) u T).card ≤ U * ((2*k+2)*N)^K d) :
    B * (Exc ((2*k+2)*N) u T).card < (B*U*(2*k+2)^K d+1) * N^K d := by
  apply lt_of_le_of_lt (Nat.mul_le_mul_left B h)
  rw [mul_pow,add_mul,one_mul,← mul_assoc,← mul_assoc]
  exact Nat.lt_add_of_pos_right (by positivity)

theorem tile_inside {S : Finset (Point d)} {x : Point d} {N h k : ℕ}
    (hx : x ∈ box d (2*k*N)) (hN : h ≤ N)
    (hs : ∀ z ∈ S, z-x ∈ box d N) :
    ∀ z ∈ S, tile h z ⊆ box d ((2*k+2)*N) := by
  intro z hz y hy
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  have h := add_box hw (add_box (hs z hz) hx)
  rw [sub_add_cancel] at h
  exact box_mono (by rw [add_mul]; omega) h

theorem scales {a C : ℝ} {k N R : ℕ} (ha : 0 < a) (hk : 0 < k)
    (hk' : C ≤ a*k/2) (hle : k*N ≤ R) :
    C*N + a/8 * (((2*k+2)*N:ℕ):ℝ) ≤ a*R := by
  have h₁ : (k:ℝ)*N ≤ R := by exact_mod_cast hle
  have h₂ : (1:ℝ) ≤ k := by exact_mod_cast hk
  push_cast
  have ht := mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg N)
  have hs := mul_le_mul_of_nonneg_right h₂ (mul_nonneg ha.le (Nat.cast_nonneg N))
  linarith only [ht,hs,mul_le_mul_of_nonneg_left h₁ ha.le]

theorem choose_radius {k R h L : ℕ} (hk : 0 < k) (hr : k*(3*h+L+1) ≤ R) :
    ∃ N : ℕ, 3*h ≤ N ∧ L ≤ (2*k+2)*N ∧ 0 < N ∧ k*N ≤ R ∧ R ≤ 2*k*N := by
  let N := R/k
  have hn : 3*h+L+1 ≤ N := (Nat.le_div_iff_mul_le hk).mpr (by rwa [mul_comm])
  have hu : R < (N+1)*k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (R/k))
  have hl : k ≤ k*N := Nat.le_mul_of_pos_right k (by omega)
  have hL : N ≤ (2*k+2)*N := Nat.le_mul_of_pos_left N (by omega)
  rw [add_mul,one_mul,mul_comm N] at hu
  exact ⟨N,by omega,by omega,by omega,Nat.mul_div_le R k,by rw [mul_assoc]; omega⟩

/-- The small type conclusion is pointwise in P. No determinant estimate
is needed when h is fixed before letting the outer radius tend to infinity. -/
theorem small_type {B : Set (Word d)} (hsep : Separated d) (hp : UniformPower B)
    {u : Point d → ℝ} (hu : Harmonic u) (hc : SmallExponentialNorm u) : SmallType B u := by
  obtain ⟨J,C,_,hC,hs⟩ := hsep
  intro a ha _
  obtain ⟨k,hk'⟩ := exists_nat_gt (2*C/a)
  have hk : 0 < k := by exact_mod_cast (show (0:ℝ) < k from (by positivity : 0 < 2*C/a).trans hk')
  have hca : C ≤ a*k/2 := by linarith [(div_lt_iff₀ ha).mp hk']
  obtain ⟨U,L,hL⟩ := hc (a/8) (by positivity)
  obtain ⟨m,h,hm,hh,hp'⟩ := hp (J*U*(2*k+2)^K d+1)
  refine ⟨m,hm,fun P hP => ?_⟩
  obtain ⟨D,hD,hb⟩ := fixed_box_bound (hp' P hP)
  let R₀ := k*(3*h+L+1)
  have main (R : ℕ) (hR : R₀ ≤ R) (x : Point d) (hx : x ∈ box d R) :
      |applyWord P u x| ≤ D*exp (a*R) := by
    by_cases hv : applyWord P u x = 0
    · rw [hv,abs_zero]
      positivity
    obtain ⟨N,hN,hl,hn,hle,hge⟩ := choose_radius hk hR
    obtain ⟨S,hd,hn',hz⟩ := hs (applyWord P u) (harmonic P hu) x hv N h hh hN
    let T := exp (a/8 * (((2*k+2)*N:ℕ):ℝ))
    have hi := tile_inside (box_mono hge hx) (by omega : h ≤ N)
      (S:=S) (fun z h => (hz z h).1)
    have hcount : (Exc ((2*k+2)*N) u T).card ≤ U*((2*k+2)*N)^K d := by
      simpa only [Exc,T,Real.norm_eq_abs] using hL _ hl
    obtain ⟨z,hz',hc'⟩ := charge u S T hd hn' hi (charge_input hn hcount)
    have hm' := hb _ (translate hu z) T (exp_pos _).le hc'
    rw [translate_word,zero_add] at hm'
    have hg := (hz z hz').2.trans_le hm'
    have ht := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (scales ha hk hca hle)) hD
    apply (mul_le_mul_iff_right₀ (exp_pos (-C*N))).mp
    refine hg.le.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left ht (exp_pos _).le))
    rw [mul_left_comm,← exp_add,neg_mul,neg_add_cancel_left]
  refine ⟨(D+1)*exp (a*R₀),by positivity,fun R x hx => ?_⟩
  have ht := main (R₀+R) (by omega) x (box_mono (by omega) hx)
  rw [mul_assoc,← exp_add,← mul_add,← Nat.cast_add]
  exact ht.trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le)

end CriticalLattice.Filtering
