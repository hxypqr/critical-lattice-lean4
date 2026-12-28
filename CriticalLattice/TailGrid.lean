import CriticalLattice.TailTests
import CriticalLattice.Finish

/-!
# A counting substitute for sitewise projection

Take an overfull residue class of large values and form a linear
combination of its cardinal functions in the kernel of restriction to
the negative sites. Scaling by the largest coefficient gives a test
with value of modulus one somewhere in the given class.
-/

noncomputable section
namespace CriticalLattice.Tails
open Finset Real Translation
open scoped Classical

variable {d m n R B L : ℕ} {p q u : Point d → ℝ}

def blend (B m : ℕ) (S : Finset (Point d)) (c : S → ℝ) (x : Point d) :=
  ∑ z : S, c z * spike B m z x

lemma blend_test (B m : ℕ) (S : Finset (Point d)) (c : S → ℝ) :
    Test (1+d*(m*2)) (blend B m S c) := by
  unfold blend
  exact Test.sum (m:=1+d*(m*2)) univ (fun z : S => fun x => c z * spike B m z.val x)
    fun z => (Test.const (d:=d) (c z)).mul (spike_test B m z.val)

lemma eliminate (B m : ℕ) {S E : Finset (Point d)} (h : E.card < S.card) :
    ∃ c : S → ℝ, (∀ z, |c z| ≤ 1) ∧ (∃ z, |c z| = 1) ∧
      ∀ x ∈ E, blend B m S c x = 0 := by
  let T : (S → ℝ) →ₗ[ℝ] (E → ℝ) := {
    toFun := fun c x => blend B m S c x
    map_add' := by intro a b; funext x; simp [blend,add_mul,sum_add_distrib]
    map_smul' := by intro a v; funext x; simp [blend,mul_sum,mul_assoc] }
  have hk : T.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt
    (by simpa only [Module.finrank_pi,Fintype.card_coe] using h)
  obtain ⟨c,hc,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hn
  obtain ⟨w,_,hw⟩ := exists_max_image univ (fun i => |c i|) ⟨z,mem_univ _⟩
  have hp : 0 < |c w| := (abs_pos.mpr hz).trans_le (hw z (mem_univ z))
  refine ⟨|c w|⁻¹ • c,?_,⟨w,?_⟩,?_⟩
  · intro i
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
    exact hw i (mem_univ _)
  · rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  · intro x hx
    exact congrFun (LinearMap.mem_ker.mp (T.ker.smul_mem (|c w|⁻¹) hc)) ⟨x,hx⟩

theorem grid_test {S E : Finset (Point d)} (hs : S ⊆ box d (2*R))
    (hb : 0 < B) (hm : 4*R ≤ B*m)
    (h : (2*B+1)^d * E.card < S.card) :
    ∃ (p : Point d → ℝ), Test (1+d*(m*2)) p ∧
      (∃ x ∈ S, |p x| = 1) ∧ (∀ x ∈ E, p x = 0) ∧
      ∀ x ∈ box d R, |p x| ≤ ((4*R+1:ℕ):ℝ)^d * exp (4*d*m) := by
  have hm' : ∀ x ∈ S, color B x ∈ box d B := by
    intro x _
    rw [mem_box]
    intro i
    unfold color
    have hp : 0 < (B:ℤ) := by omega
    have := Int.emod_nonneg (x i) hp.ne'
    have := Int.emod_lt_of_pos (x i) hp
    omega
  rw [← card_box (R:=B) (d:=d)] at h
  obtain ⟨y,_,hy⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hm' h
  let A := S.filter fun x => color B x = y
  have has : A ⊆ S := filter_subset _ _
  obtain ⟨c,hc,⟨z,hz⟩,he⟩ := eliminate B m (S:=A) hy
  refine ⟨_,blend_test B m A c,⟨z,has z.property,?_⟩,he,?_⟩
  · unfold blend
    rw [Fintype.sum_eq_single z,spike_self,mul_one,hz]
    intro w hw
    have heq : color B w.val = color B z.val :=
      (mem_filter.mp w.property).2.trans (mem_filter.mp z.property).2.symm
    rw [spike_off hb hm (hs (has z.property)) (hs (has w.property)) heq
      (fun h => hw (Subtype.ext h)),mul_zero]
  · intro x hx
    unfold blend
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b:=∑ _ : A, exp (4*d*m)) ?_ ?_
    · refine sum_le_sum (fun w _ => ?_)
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hc w)).trans
        (spike_bound hb hm hx (hs (has w.property)))
    · rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
      have := card_le_card (has.trans hs)
      rw [card_box] at this
      rw [show 2 * (2 * R)+1 = 4 * R + 1 by ring] at this
      exact_mod_cast this

end CriticalLattice.Tails
