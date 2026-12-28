import CriticalLattice.LayerMask
import CriticalLattice.LayerGrowth

/-! Transport the large-value count back through a signed block sum.
Every summand ends on exactly the same target layer. -/
noncomputable section
open Finset Real
open scoped Classical
namespace CriticalLattice.Filtering
variable {d : ℕ} {u v : Point d → ℝ}

namespace Layer
variable {P : Direction d} {a : Label d} {η : ℝ} {A B : ℕ}

def Mass (P : Direction d) (u : Point d → ℝ) (η : ℝ) (A : ℕ) (a : Label d) :=
  ∃ N : ℕ, ∀ R ≥ N, R ^ K d ≤
    A * ((largeSites u η R).filter fun x => level P x = a).card

def Thick (P : Direction d) (u : Point d → ℝ) (η : ℝ) (A B : ℕ) :=
  ∀ x, u x ≠ 0 → ∃ a, level P x - a ∈ box (d-K d) B ∧ Mass P u η A a

theorem Thick.amplified (ht : Thick P u η A B) (he : 0 < η) : Amplified u := by
  refine ⟨η,he,A,B,fun x hx => ?_⟩
  obtain ⟨a,ha,N,hN⟩ := ht x hx
  let Q : Plane d := { P.val with level := a }
  refine ⟨N,fun R hR => ⟨Q,?_,?_⟩⟩
  · refine ⟨_,ha,fun i => ?_⟩
    change level P x i = (a + (level P x - a)) i
    rw [add_comm,sub_add_cancel]
  · refine (hN R hR).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro y hy
    obtain ⟨hy,h⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,fun i => congrFun h i⟩

theorem delta_small (i : Fin (d-K d)) (s : Bool) :
    delta i s ∈ box (d-K d) 1 := by
  rw [mem_box]
  intro j
  by_cases h : j = i
  · subst j; cases s <;> simp [delta]
  · simp [delta,h]

theorem signed_steps (i : Fin (d-K d)) (s : Bool) (z : Point d)
    (hz : z ∈ (blockGenerator P i s).steps) : level P z = delta i s := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  exact signed P hj s

theorem Mass.transfer {i : Fin (d-K d)} {s : Bool} (he : 0 < η)
    (h : Mass P ((blockGenerator P i s).avg u) η A a) :
    Mass P u (η/2) (2^K d*A*3) (a + delta i s) := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N+2,fun R hR => ?_⟩
  let g := blockGenerator P i s
  let T := (largeSites u (η/2) R).filter fun x => level P x = a + delta i s
  have hc : ((largeSites (g.avg u) η (R-1)).filter fun x => level P x = a).card ≤
      Fintype.card {z // z ∈ g.steps} * T.card := by
    convert Amplification.count_shifted (p := fun x => level P x = a) (S := T)
      (fun z : {z // z ∈ g.steps} => z.val) (largeSites (g.avg u) η (R-1)) ?_ using 1
    · congr 2
    intro x hx hx'
    obtain ⟨hb,ht⟩ := mem_filter.mp hx
    rw [Real.norm_eq_abs] at ht
    have hrate : η/2*R ≤ η*((R-1:ℕ):ℝ) := by
      have hh : (R:ℝ) ≤ 2*((R-1:ℕ):ℝ) := by exact_mod_cast (by omega : R ≤ 2*(R-1))
      linarith only [mul_le_mul_of_nonneg_left hh he.le]
    by_contra! hn
    apply ht.not_ge
    apply g.large
    intro z hz
    by_contra! hu
    apply hn ⟨z,hz⟩
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨box_mono (by omega) (add_box hb (g.unit z hz).in_box),?_⟩,?_⟩
    · rw [Real.norm_eq_abs]
      exact (exp_le_exp.mpr hrate).trans_lt hu
    · change level P (x+z) = _
      rw [map_add,hx',signed_steps i s z hz]
  have hg : Fintype.card {z // z ∈ g.steps} ≤ 3 := by
    rw [Fintype.card_coe]
    apply card_image_le.trans
    rcases P.val.shape i with h|⟨_,h⟩ <;> omega
  refine (Nat.pow_le_pow_left (show R ≤ 2*(R-1) by omega) _).trans ?_
  rw [mul_pow]
  refine (Nat.mul_le_mul_left _ (hN (R-1) (by omega))).trans ?_
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (hc.trans (Nat.mul_le_mul_right _ hg)))).trans_eq (by simp [T,mul_assoc])

end Layer

end CriticalLattice.Filtering
