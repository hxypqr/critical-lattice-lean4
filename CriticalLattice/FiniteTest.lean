import CriticalLattice.FixedOrder

/-! A qualitative finite-dimensional estimate suffices for filtering.
The box radius is frozen after applying the uniform power theorem. -/
noncomputable section
open Finset Real
open scoped Classical
namespace CriticalLattice.Filtering
variable {d : ℕ}

def harmonics (d : ℕ) : Submodule ℝ (Point d → ℝ) where
  carrier := {u | Harmonic u}
  zero_mem' := harmonic_const 0
  add_mem' := fun hu hv => Harmonic.add hu hv
  smul_mem' := by
    intro a u hu x
    change Harmonic u at hu
    simp only [Pi.smul_apply,← smul_add,← Finset.smul_sum,← hu x]
    exact smul_comm _ _ _

def restrict (S : Finset (Point d)) : harmonics d →ₗ[ℝ] (S → ℝ) where
  toFun u z := u.val z.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem translate_word (P : Word d) (u : Point d → ℝ) (x y : Point d) :
    applyWord P (fun z => u (z+x)) y = applyWord P u (y+x) := by
  induction P generalizing y with
  | nil => rfl
  | cons g P ih => simp only [cons,g.avg_apply,ih,add_right_comm y x]

/-- Uniform cost of testing a harmonic function through data on a fixed finite set. -/
theorem through_finite (P : Word d) (S : Finset (Point d))
    (h : ∀ u : Point d → ℝ, Harmonic u → (∀ y ∈ S, u y = 0) → applyWord P u 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Point d → ℝ, Harmonic u → ∀ T : ℝ, 0 ≤ T →
      (∀ y ∈ S, |u y| ≤ T) → |applyWord P u 0| ≤ C*T := by
  let F := restrict S
  let L : harmonics d →ₗ[ℝ] ℝ := (LinearMap.proj (0 : Point d)).comp
    ((applyWord P).comp (harmonics d).subtype)
  have hr : F.rangeRestrict.range = ⊤ := by
    refine LinearMap.range_eq_top.mpr ?_
    rintro ⟨_,u,rfl⟩
    exact ⟨u,rfl⟩
  obtain ⟨σ,hσ⟩ := LinearMap.exists_rightInverse_of_surjective _ hr
  let R : F.range →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (L.comp σ)
  refine ⟨‖R‖,norm_nonneg R,fun u hu T ht hb => ?_⟩
  let w : harmonics d := ⟨u,hu⟩
  let z := F.rangeRestrict w
  have he : F.rangeRestrict (σ z) = z := LinearMap.congr_fun hσ z
  have hk : L (w - σ z) = 0 := by
    apply h _ (w - σ z).property
    intro y hy
    have hw : F.rangeRestrict (w - σ z) = 0 := by rw [map_sub,he]; exact sub_self _
    exact congrArg (fun t : F.range => t.val ⟨y,hy⟩) hw
  rw [map_sub,sub_eq_zero] at hk
  have hn : ‖z‖ ≤ T := by
    change ‖F w‖ ≤ T
    exact (pi_norm_le_iff_of_nonneg ht).mpr fun y => by
      rw [Real.norm_eq_abs]
      exact hb _ y.property
  change |L w| ≤ _
  rw [hk,← Real.norm_eq_abs]
  exact (R.le_opNorm z).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg R))

def Exc (h : ℕ) (u : Point d → ℝ) (T : ℝ) :=
  (box d h).filter fun y => T < |u y|

def UniformPower (B : Set (Word d)) : Prop :=
  ∀ A : ℕ, ∃ M h : ℕ, 0 < M ∧ 0 < h ∧ ∀ P, Power B M P →
    ∀ u : Point d → ℝ, Harmonic u → (Exc h u 0).card ≤ A * h^K d → applyWord P u 0 = 0

theorem fixed_box_bound {P : Word d} {h N : ℕ}
    (hP : ∀ u : Point d → ℝ, Harmonic u → (Exc h u 0).card ≤ N → applyWord P u 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Point d → ℝ, Harmonic u → ∀ T : ℝ, 0 ≤ T →
      (Exc h u T).card ≤ N → |applyWord P u 0| ≤ C*T := by
  let W := (box d h).powerset.filter (fun E => E.card ≤ N)
  have hE (E : Finset (Point d)) (he : E ∈ W) :
      ∀ u : Point d → ℝ, Harmonic u → (∀ y ∈ box d h \ E, u y = 0) → applyWord P u 0 = 0 := by
    intro u hu hz
    apply hP u hu
    apply le_trans (card_le_card ?_) (mem_filter.mp he).2
    intro y hy
    obtain ⟨hy,hh⟩ := mem_filter.mp hy
    by_contra hn
    rw [hz y (mem_sdiff.mpr ⟨hy,hn⟩),abs_zero] at hh
    exact (lt_irrefl _ hh)
  choose! C hc hb using fun E he => through_finite _ _ (hE E he)
  have hW : W.Nonempty := ⟨∅,by simp [W]⟩
  obtain ⟨E,hE,hmax⟩ := W.exists_max_image C hW
  refine ⟨C E,hc E hE,fun u hu T ht hcount => ?_⟩
  have hm : Exc h u T ∈ W := mem_filter.mpr
    ⟨mem_powerset.mpr (filter_subset _ _),hcount⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (hmax _ hm) ht)
  apply hb _ hm u hu T ht
  intro y hy
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  exact le_of_not_gt (fun h => hn (mem_filter.mpr ⟨hy,h⟩))

end CriticalLattice.Filtering
