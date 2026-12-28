import CriticalLattice.LayerMass

/-!
# Amplification for every power of one signed direction

On a good layer use growth and separation on the restriction itself.
A bad layer has a nonzero lower-order block average within one level.
Induct on the order and transfer the count back through the average.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace CriticalLattice.Filtering
variable {d : ℕ} {u v : Point d → ℝ}

namespace Layer
variable {P : Direction d} {a : Label d} {η : ℝ} {A B : ℕ}

theorem lower_order {n : ℕ} (h : Killed (oneRound [P]) (n+1) u)
    (i : Fin (d-K d)) (s : Bool) :
    Killed (oneRound [P]) n ((blockGenerator P i s).avg u) := by
  intro Q hQ
  rw [commute_one]
  exact h ([blockGenerator P i s]++Q) ⟨_,⟨i,s,[],rfl,rfl⟩,Q,hQ,rfl⟩

theorem Mass.mono {θ : ℝ} {D : ℕ} (h : Mass P u η A a) (he : θ ≤ η)
    (ha : A ≤ D) : Mass P u θ D a := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,fun R hR => (hN R hR).trans (Nat.mul_le_mul ha (card_le_card ?_))⟩
  intro y hy
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  obtain ⟨hb,hh⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hb,(exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg R))).trans_lt hh⟩,hy'⟩

theorem good_mass (hd : 3 ≤ d) (hs : Separated d) :
    ∃ η : ℝ, 0 < η ∧ ∃ A : ℕ, ∀ (P : Direction d) (v : Point d → ℝ) (x : Point d),
      Harmonic v → v x ≠ 0 → Good P (level P x) v → Mass P v η A (level P x) := by
  obtain ⟨η,he,A,hA⟩ := kernel_mass (by omega) hs
  refine ⟨η,he,A,fun P v x hv hx hg => ?_⟩
  let i : Fin (d-K d) := ⟨0,Nat.sub_pos_of_lt (K_lt hd)⟩
  obtain ⟨L,hL⟩ := hA _ _ (harmonic hv hg) (kill hg i true)
    ⟨x,by simpa [restrict] using hx⟩
  refine ⟨L,fun R hR => (hL R hR).trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro y hy
  obtain ⟨hb,ht⟩ := mem_filter.mp hy
  by_cases h : level P y = level P x
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hb,by simpa [restrict,h] using ht⟩,h⟩
  · simp [restrict,h] at ht
    exact False.elim ((exp_pos _).not_gt ht)

theorem uniform (hd : 3 ≤ d) (hs : Separated d) (n : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∃ A : ℕ, ∀ (P : Direction d) (v : Point d → ℝ),
      Harmonic v → Killed (oneRound [P]) n v → Thick P v η A (2*n) := by
  induction n with
  | zero =>
    refine ⟨1,one_pos,1,fun P v _ hk x hx => ?_⟩
    exact (hx (congrFun (hk [] rfl) x)).elim
  | succ n ih =>
    obtain ⟨θ,ht,D,hD⟩ := good_mass hd hs
    obtain ⟨η,he,A,hA⟩ := ih
    refine ⟨min θ (η/2),lt_min ht (by positivity),D+2^K d*A*3,
      fun P v hv hk x hx => ?_⟩
    by_cases hg : Good P (level P x) v
    · exact ⟨level P x, by rw [sub_self]; exact mem_box.mpr (fun j => by simp; omega), (hD P v x hv hx hg).mono (min_le_left _ _) (by omega)⟩
    unfold Good at hg
    push Not at hg
    obtain ⟨i,s,y,hy,hy'⟩ := hg
    obtain ⟨a,ha,hm⟩ := hA P _ ((blockGenerator P i s).harmonic hv)
      (lower_order hk i s) y hy'
    refine ⟨a + delta i s,?_,
      (hm.transfer he).mono (min_le_right _ _) (Nat.le_add_left ..)⟩
    have hd' := delta_small (d := d) i s
    rw [mem_box] at ha hd' ⊢
    intro j
    specialize ha j
    specialize hd' j
    rcases hy with h|h <;> rw [← h] <;>
      simp only [Pi.sub_apply,Pi.add_apply] at * <;> omega

theorem amplification (hd : 3 ≤ d) (hs : Separated d) (n : ℕ) (hu : Harmonic u)
    (hk : Killed (oneRound [P]) n u) : Amplified u := by
  obtain ⟨_,he,_,hh⟩ := uniform hd hs n
  exact (hh P u hu hk).amplified he

theorem support (hd : 3 ≤ d) (hs : Separated d) (n : ℕ) (hu : Harmonic u)
    (hk : Killed (oneRound [P]) n u) (ht : SmallExponentialNorm u) : PlaneSupported u :=
  (amplification hd hs n hu hk).supported ht

end Layer

end CriticalLattice.Filtering
