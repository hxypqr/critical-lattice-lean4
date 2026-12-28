import CriticalLattice.Window

/-!
# A growth lemma replacing the walk argument in Section 9

The negative part is a nonnegative subsolution. Its quadratic flux through a
cube controls the energy on the cube. Sparse shells give a Poincaré estimate
by translating every site to holes along paths of bounded length.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace CriticalLattice.Filtering.Window
variable {d : ℕ} {v : Point d → ℝ} {n h L r R : ℕ}

def Subsolution (v : Point d → ℝ) : Prop :=
  (∀ x, 0 ≤ v x) ∧ ∀ x, 2*d*v x ≤ nbr v x

def loss (u : Point d → ℝ) (x : Point d) : ℝ := max 0 (-u x)

theorem loss_sub {u : Point d → ℝ} (hu : Harmonic u) : Subsolution (loss u) := by
  refine ⟨fun _ => le_max_left _ _, fun x => ?_⟩
  by_cases h : 0 ≤ u x
  · rw [show loss u x = 0 from max_eq_left (neg_nonpos.mpr h),mul_zero]
    exact sum_nonneg fun i _ => add_nonneg (le_max_left _ _) (le_max_left _ _)
  rw [show loss u x = -u x from max_eq_right (by linarith),mul_neg,
    ← smul_eq_mul, hu x, ← Finset.sum_neg_distrib]
  exact sum_le_sum fun i _ => by
    rw [neg_add]
    exact add_le_add (le_max_right _ _) (le_max_right _ _)

def grad (v : Point d → ℝ) (x : Point d) : ℝ :=
  ∑ i, ((v (x+axis i)-v x)^2 + (v (x-axis i)-v x)^2)

def flux (v : Point d → ℝ) (x : Point d) : ℝ :=
  ∑ i, ((v (x+axis i)^2-v x^2) + (v (x-axis i)^2-v x^2))

def flow (v : Point d → ℝ) (r : ℕ) : ℝ := ∑ x ∈ box d r, flux v x

theorem grad_nonneg (v : Point d → ℝ) (x) : 0 ≤ grad v x :=
  sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem Subsolution.le_flux (hv : Subsolution v) (x : Point d) : grad v x ≤ flux v x := by
  have he : flux v x - grad v x = 2*v x*(nbr v x - 2*d*v x) := by
    unfold flux grad nbr
    have h : 2*d*v x = ∑ _i : Fin d, 2*v x := by simp; ring
    rw [h,← sum_sub_distrib,← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  exact sub_nonneg.mp (he.ge.trans' (mul_nonneg (mul_nonneg (by norm_num) (hv.1 x))
    (sub_nonneg.mpr (hv.2 x))))

theorem Subsolution.flux_nonneg (hv : Subsolution v) (x) : 0 ≤ flux v x :=
  (grad_nonneg _ _).trans (hv.le_flux x)

theorem Subsolution.mono (hv : Subsolution v) (hr : r ≤ R) : flow v r ≤ flow v R :=
  sum_le_sum_of_subset_of_nonneg (box_mono hr) fun x _ _ => hv.flux_nonneg x

theorem Subsolution.pos_flow {x : Point d} (hv : Subsolution v)
    (hx : x ∈ box d r) (i : Fin d) :
    (v (x+axis i)-v x)^2 ≤ flow v r ∧ (v (x-axis i)-v x)^2 ≤ flow v r := by
  have h : (v (x+axis i)-v x)^2 + (v (x-axis i)-v x)^2 ≤ grad v x :=
    single_le_sum (f:=fun j => (v (x+axis j)-v x)^2 + (v (x-axis j)-v x)^2)
      (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ i)
  have h' : grad v x ≤ flow v r := (hv.le_flux _).trans
    (single_le_sum (fun z _ => hv.flux_nonneg z) hx)
  exact ⟨(le_add_of_nonneg_right (sq_nonneg _)).trans (h.trans h'),
    (le_add_of_nonneg_left (sq_nonneg _)).trans (h.trans h')⟩

theorem step_sum (hv : Subsolution v) (S : Finset (Point d)) (z : Point d)
    (hs : ∀ x ∈ S, x+z ∈ box d R) (i : Fin d) :
    (∑ x ∈ S, (v (x+z+axis i)-v (x+z))^2) ≤ flow v R ∧
    (∑ x ∈ S, (v (x+z-axis i)-v (x+z))^2) ≤ flow v R := by
  have hi : S.image (fun x => x+z) ⊆ box d R := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hs x hx
  have he : (∑ x ∈ S, flux v (x+z)) ≤ flow v R := by
    have hh := sum_le_sum_of_subset_of_nonneg (f:=flux v) hi fun x _ _ => hv.flux_nonneg x
    rw [sum_image (fun _ _ _ _ h => add_right_cancel h)] at hh
    exact hh
  have hl (x : Point d) : (v (x+z+axis i)-v (x+z))^2 +
      (v (x+z-axis i)-v (x+z))^2 ≤ flux v (x+z) := by
    refine le_trans ?_ (hv.le_flux _)
    exact single_le_sum (f:=fun j =>
      (v (x+z+axis j)-v (x+z))^2 + (v (x+z-axis j)-v (x+z))^2)
      (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ i)
  exact ⟨(sum_le_sum fun x _ => (le_add_of_nonneg_right (sq_nonneg _)).trans (hl x)).trans he,
    (sum_le_sum fun x _ => (le_add_of_nonneg_left (sq_nonneg _)).trans (hl x)).trans he⟩

private theorem join_sq (a b c : ℝ) (n : ℕ) :
    (n:ℝ)*(a-c)^2 ≤ ((n:ℝ)+1)*(b-c)^2 + n*((n:ℝ)+1)*(a-b)^2 := by
  nlinarith [sq_nonneg ((n:ℝ)*(a-b)-(b-c))]

theorem walk_sum (hv : Subsolution v) (S : Finset (Point d)) (hs : S ⊆ box d r)
    {z : Point d} (hw : Walk n z) (hR : r+n ≤ R) :
    ∑ x ∈ S, (v (x+z)-v x)^2 ≤ (n:ℝ)^2 * flow v R := by
  have hf : 0 ≤ flow v R := sum_nonneg fun x _ => hv.flux_nonneg x
  induction hw with
  | nil => simp
  | @wait n z hw ih =>
    refine (ih (by omega)).trans (mul_le_mul_of_nonneg_right ?_ hf)
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ n) _
  | @step n z hw i ih | @back n z hw i ih =>
    have hh := step_sum hv S z (R:=R)
      (fun x hx => box_mono (by omega : r+n ≤ R) (add_box (hs hx) hw.in_box)) i
    have aux (w : Point d) (he : ∑ x ∈ S, (v (x+w)-v (x+z))^2 ≤ flow v R) :
        ∑ x ∈ S, (v (x+w)-v x)^2 ≤ ((n+1:ℕ):ℝ)^2 * flow v R := by
      by_cases hn : n = 0
      · subst n
        cases hw
        simpa using he
      have h := sum_le_sum (s:=S) fun x _ => join_sq (v (x+w)) (v (x+z)) (v x) n
      rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum] at h
      apply (mul_le_mul_iff_right₀ (by positivity : 0 < (n:ℝ))).mp
      refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))
        (mul_le_mul_of_nonneg_left he (by positivity))).trans_eq ?_)
      push_cast
      ring
    first | exact aux _ (by simp only [← add_assoc];exact hh.1)
          | exact aux _ (by simp only [← add_sub_assoc];exact hh.2)

theorem walk_single (i : Fin d) (a : ℤ) (ha : -(h:ℤ) ≤ a ∧ a ≤ h) :
    Walk h (Pi.single i a : Point d) := by
  induction h generalizing a with
  | zero =>
    have : a = 0 := by omega
    simpa [this] using (Walk.nil (d:=d))
  | succ h ih =>
    rcases lt_trichotomy a 0 with hl|he|hg
    · have hw := (ih (a+1) (by omega)).back i
      unfold axis at hw
      rwa [← Pi.single_sub,add_sub_cancel_right] at hw
    · subst a
      simpa using (Walk.nil (d:=d)).mono (Nat.zero_le (h+1))
    · have hw := (ih (a-1) (by omega)).step i
      unfold axis at hw
      rwa [← Pi.single_add,sub_add_cancel] at hw

theorem walk_box {z : Point d} (hz : z ∈ box d h) : Walk (d*h) z := by
  have aux (S : Finset (Fin d)) : Walk (S.card*h) (∑ i ∈ S, (Pi.single i (z i) : Point d)) := by
    induction S using Finset.induction_on with
    | empty => simpa using (Walk.nil (d:=d))
    | @insert i S hi ih =>
      rw [sum_insert hi,card_insert_of_notMem hi,add_mul,one_mul,add_comm (S.card*h)]
      exact (walk_single i _ (mem_box.mp hz i)).concat ih
  have he : ∑ i, (Pi.single i (z i) : Point d) = z := by
    funext i
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single i z
  simpa only [he,card_univ,Fintype.card_fin] using aux univ

def shell (d r R : ℕ) := box d R \ box d r

def mass (v : Point d → ℝ) (S : Finset (Point d)) : ℝ := ∑ x ∈ S, v x ^ 2

/-- Each site sees holes in at least half of its allowed translates. -/
theorem holes (S T : Finset (Point d)) (v : Point d → ℝ)
    (ht : ∀ x ∈ S, ∀ z ∈ box d h, v (x+z) ≠ 0 → x+z ∈ T)
    (hc : 2*T.card ≤ (box d h).card) :
    ((box d h).card:ℝ) * mass v S ≤
      2 * ∑ z ∈ box d h, ∑ x ∈ S, (v (x+z)-v x)^2 := by
  rw [mass,sum_comm,mul_sum,mul_sum]
  apply sum_le_sum
  intro x hx
  let U := (box d h).filter (fun z => v (x+z) ≠ 0)
  have hU : U.image (fun z => x+z) ⊆ T := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact ht x hx z (mem_filter.mp hz).1 (mem_filter.mp hz).2
  have hn := card_le_card hU
  rw [card_image_of_injective _ (fun _ _ e => add_left_cancel e)] at hn
  let V := box d h \ U
  have hv : (box d h).card ≤ 2*V.card := by
    unfold V
    rw [card_sdiff_of_subset (show U ⊆ box d h from filter_subset _ _)]
    omega
  have hle : ((box d h).card:ℝ) ≤ 2*V.card := by exact_mod_cast hv
  refine (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans ?_
  rw [mul_assoc,← nsmul_eq_mul,← sum_const]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hvs : V ⊆ box d h := sdiff_subset
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun z => (v (x+z)-v x)^2)
    hvs (fun _ _ _ => sq_nonneg _))
  apply sum_le_sum
  intro z hz
  have he : v (x+z) = 0 := by
    by_contra hh
    exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hvs hz,hh⟩)
  simp [he]

theorem sparse_mass (hv : Subsolution v) (S T : Finset (Point d))
    (hs : S ⊆ box d r) (hR : r+d*h ≤ R)
    (ht : ∀ x ∈ S, ∀ z ∈ box d h, v (x+z) ≠ 0 → x+z ∈ T)
    (hc : 2*T.card ≤ (box d h).card) :
    mass v S ≤ 2 * ((d*h:ℕ):ℝ)^2 * flow v R := by
  have hp : 0 < ((box d h).card:ℝ) := by rw [card_box]; positivity
  apply (mul_le_mul_iff_right₀ hp).mp
  refine (holes S T v ht hc).trans ?_
  have hh := sum_le_sum (s:=box d h) fun _ hz => walk_sum hv S hs (walk_box hz) hR
  rw [Finset.sum_const,nsmul_eq_mul] at hh
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end CriticalLattice.Filtering.Window
