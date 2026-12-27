import CriticalLattice.Variance

/-! Nonnegative lattice Liouville theorem, including the normalization and
extreme point argument used at the beginning of Section 9. -/
noncomputable section
open Finset
open Set (Icc)
open scoped Classical
namespace CriticalLattice.Liouville
variable {d : ℕ} {u v : Point d → ℝ}

def Sphere (d : ℕ) : Set (Point d → ℝ) :=
  {u | Harmonic u ∧ (∀ x, 0 ≤ u x) ∧ u 0 = 1}

theorem smul (hu : Harmonic u) (c : ℝ) : Harmonic (c • u) := by
  intro x
  simp only [Pi.smul_apply,← smul_add,← Finset.smul_sum,← hu x]
  exact smul_comm _ _ _

theorem sphere_convex (d : ℕ) : Convex ℝ (Sphere d) := by
  rintro u ⟨hu,hp,h₁⟩ v ⟨hv,hq,h₂⟩ a b ha hb he
  exact ⟨(smul hu _).add (smul hv _),fun x =>
    add_nonneg (mul_nonneg ha (hp x)) (mul_nonneg hb (hq x)),by simp [h₁,h₂,he]⟩

theorem nbr_bound (hu : Harmonic u) (hp : ∀ x, 0 ≤ u x) (x : Point d) (i : Fin d) :
    u (x+axis i) ≤ 2*d*u x ∧ u (x-axis i) ≤ 2*d*u x := by
  have h : u (x+axis i) + u (x-axis i) ≤ Filtering.nbr u x :=
    single_le_sum (f:=fun j => u (x+axis j)+u (x-axis j))
      (fun j _ => add_nonneg (hp _) (hp _)) (mem_univ i)
  rw [← show (2:ℝ)*d*u x = Filtering.nbr u x from hu x] at h
  exact ⟨(le_add_of_nonneg_right (hp _)).trans h,(le_add_of_nonneg_left (hp _)).trans h⟩

theorem walk_bound (hu : Harmonic u) (hp : ∀ x, 0 ≤ u x) {n : ℕ} {z : Point d}
    (w : Walk n z) : u z ≤ (2*d+1:ℝ)^n*u 0 := by
  induction w with
  | nil => simp
  | @step n z _ i ih =>
    rw [pow_succ',mul_assoc]
    exact (nbr_bound hu hp z i).1.trans
      (mul_le_mul (by linarith) ih (hp z) (by positivity))
  | @back n z _ i ih =>
    rw [pow_succ',mul_assoc]
    exact (nbr_bound hu hp z i).2.trans
      (mul_le_mul (by linarith) ih (hp z) (by positivity))
  | @wait n z _ ih =>
    rw [pow_succ',mul_assoc]
    exact le_trans (one_mul (u z)).symm.le (mul_le_mul (by simp : (1:ℝ) ≤ 2*d+1) ih (hp z) (by positivity))

theorem pos (hu : Harmonic u) (hp : ∀ x, 0 ≤ u x) (hn : u ≠ 0) (x : Point d) : 0 < u x := by
  by_contra! hx
  apply hn
  ext y
  obtain ⟨_,hw⟩ := Walk.exists_walk (y-x)
  have h := walk_bound (Filtering.translate hu x) (fun _ => hp _) hw
  rw [sub_add_cancel,zero_add,le_antisymm hx (hp x),mul_zero] at h
  exact le_antisymm h (hp y)

theorem sphere_compact (d : ℕ) : IsCompact (Sphere d) := by
  have hc : IsClosed (Sphere d) := by
    have h₁ : IsClosed {u : Point d → ℝ | Harmonic u} := by
      unfold Harmonic
      rw [Set.setOf_forall]
      apply isClosed_iInter
      intro x
      exact isClosed_eq (by fun_prop) (by fun_prop)
    have h₂ : IsClosed {u : Point d → ℝ | ∀ x, 0 ≤ u x} := by
      rw [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    exact h₁.inter (h₂.inter (isClosed_eq (continuous_apply _) continuous_const))
  choose n hn using Walk.exists_walk (d:=d)
  have hC := isCompact_pi_infinite (s:=fun z => Icc (0:ℝ) ((2*d+1:ℝ)^n z))
    (fun _ => isCompact_Icc)
  apply hC.of_isClosed_subset hc
  rintro u ⟨hu,hp,h₁⟩ z
  exact ⟨hp _,by simpa [h₁] using walk_bound hu hp (hn z)⟩

theorem factor (he : u ∈ (Sphere d).extremePoints ℝ) (i : Fin d) (x : Point d) :
    u (x+axis i) = u (axis i) * u x := by
  obtain ⟨hu,hp,h₁⟩ := he.1
  have hpos := pos hu hp (by intro h; simp [h] at h₁)
  let m := (2*d+1 : ℝ)
  have hm : 0 < m := by unfold m; positivity
  let w : Point d → ℝ := fun y => u (y+axis i)
  have hw : Harmonic w := Filtering.translate hu _
  have hw₀ : w 0 = u (axis i) := by simp [w]
  have ht : 0 < w 0 := hpos _
  have hb y : w y < m * u y := by
    unfold w m
    linarith [(nbr_bound hu hp y i).1,hpos y]
  have hd : 0 < m - w 0 := sub_pos.mpr (by simpa only [h₁,mul_one] using hb 0)
  let f := (w 0)⁻¹ • w
  let g := (m-w 0)⁻¹ • (m • u - w)
  have hf : f ∈ Sphere d :=
    ⟨smul hw _,fun _ => mul_nonneg (inv_pos.mpr ht).le (hp _), inv_mul_cancel₀ ht.ne'⟩
  have hg : g ∈ Sphere d := by
    refine ⟨smul ((smul hu m).sub hw) _,fun y =>
      mul_nonneg (inv_pos.mpr hd).le (sub_nonneg.mpr (hb y).le),?_⟩
    simp only [g,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,h₁,mul_one,inv_mul_cancel₀ hd.ne']
  have heq : (w 0/m) • f + ((m-w 0)/m) • g = u := by
    ext y
    simp only [f,g,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    have hne := hd.ne'
    field_simp
    ring
  have hu' : f = u :=
    he.2 hf hg ⟨_,_,div_pos ht hm,div_pos hd hm,by field_simp; ring,heq⟩
  have hx : (w 0)⁻¹ * w x = u x := congrFun hu' x
  rw [← hw₀]
  change w x = w 0 * u x
  rw [← hx,mul_inv_cancel_left₀ ht.ne']



theorem extreme_constant (he : u ∈ (Sphere d).extremePoints ℝ) :
    u = fun _ => 1 := by
  obtain ⟨hu,hp,h₁⟩ := he.1
  have hpos := pos hu hp (by intro h; simp [h] at h₁)
  have hmul (i : Fin d) : u (axis i) * u (-axis i) = 1 := by
    simpa [h₁] using (factor he i (-axis i)).symm
  have hnon (i : Fin d) : 0 ≤ u (axis i) + u (-axis i) - 2 := by
    apply nonneg_of_mul_nonneg_right _ (hpos (axis i))
    nlinarith [sq_nonneg (u (axis i)-1),hmul i]
  have hs : ∑ i, (u (axis i) + u (-axis i) - 2) = 0 := by
    have hh := hu 0
    simp only [zero_add,zero_sub,h₁,smul_eq_mul,mul_one] at hh
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← hh]
    ring
  have haxis (i : Fin d) (x : Point d) : u (x+axis i) = u x := by
    have ht := (sum_eq_zero_iff_of_nonneg (fun j _ => hnon j)).mp hs i (mem_univ _)
    have heq : u (axis i) = 1 := by
      have hq : (u (axis i) - 1)^2 = 0 := by
        nlinarith [hmul i,congrArg (fun a : ℝ => a*u (axis i)) ht]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hq)
    rw [factor he,heq,one_mul]
  funext z
  obtain ⟨n,hw⟩ := Walk.exists_walk z
  induction hw with
  | nil => exact h₁
  | step h i ih => exact (haxis i _).trans ih
  | @back _ z h i ih =>
    have ht := haxis i (z-axis i)
    rw [sub_add_cancel] at ht
    exact ht.symm.trans ih
  | wait h ih => exact ih

theorem nonnegative_constant (hu : Harmonic u) (hp : ∀ x, 0 ≤ u x) : u = fun _ => u 0 := by
  by_cases hn : u = 0
  · simp [hn]; rfl
  have h := pos hu hp hn 0
  let S : Set (Point d → ℝ) := {fun _ => 1}
  have hsub : Sphere d ⊆ S := by
    rw [← closure_convexHull_extremePoints (sphere_compact d) (sphere_convex d)]
    apply closure_minimal _ isClosed_singleton
    exact convexHull_min (fun _ he => extreme_constant he) (convex_singleton _)
  have he : (u 0)⁻¹ • u = fun _ => 1 :=
    hsub ⟨smul hu _,fun _ => mul_nonneg (inv_pos.mpr h).le (hp _),inv_mul_cancel₀ h.ne'⟩
  funext x
  have hx : (u 0)⁻¹ * u x = 1 := congrFun he x
  have hy := congrArg (fun a : ℝ => u 0 * a) hx
  simpa only [mul_inv_cancel_left₀ h.ne',mul_one] using hy

theorem bounded_below_constant (hu : Harmonic u) {b : ℝ} (hb : ∀ x, b ≤ u x) :
    u = fun _ => u 0 := by
  have h := nonnegative_constant (hu.sub (harmonic_const b)) (fun x => sub_nonneg.mpr (hb x))
  ext x
  exact sub_left_inj.mp (show u x - b = u 0 - b from congrFun h x)

end CriticalLattice.Liouville
