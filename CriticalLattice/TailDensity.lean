import CriticalLattice.TailTilt
import CriticalLattice.External

/-!
# A dense small cube and a discrete polynomial estimate
-/

noncomputable section
namespace CriticalLattice.Tails
open Finset Real Translation
open scoped Classical

variable {d m n R B L : ℕ} {p q u : Point d → ℝ}


def gamma (d : ℕ) : ℝ := (2*2^d : ℝ)⁻¹

lemma gamma_pos (d : ℕ) : 0 < gamma d := by unfold gamma; positivity

lemma gamma_le (d : ℕ) : gamma d ≤ 1 := by
  unfold gamma
  exact inv_le_one_of_one_le₀ (by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=d)])

lemma dense_cube (h : B ≤ R) (s : Finset (Point d)) (hs : s ⊆ box d R)
    (hc : (box d R).card ≤ 2*s.card) :
    ∃ y ∈ box d (2*R), gamma d * (box d B).card ≤
      (((box d B).filter fun x => x+y ∈ s).card:ℝ) := by
  let f (y x : Point d) := if x+y ∈ s then (1:ℝ) else 0
  have h1 (x : Point d) (hx : x ∈ box d B) :
      (s.card:ℝ) ≤ ∑ y ∈ box d (2*R), f y x := by
    have hsub : s.image (fun z => z - x) ⊆ box d (2*R) := by
      intro w hw
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
      rw [mem_box]
      intro i
      have := mem_box.mp (hs hz) i
      have := mem_box.mp hx i
      rw [Pi.sub_apply]
      omega
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun y => f y x)
      hsub fun _ _ _ => by unfold f; split <;> norm_num)
    rw [sum_image (by intro a _ b _ he;exact sub_left_inj.mp he)]
    simp [f]
  by_contra! hbad
  have hp : (box d (2*R)).Nonempty := ⟨0,by simp⟩
  have hh : ∑ y ∈ box d (2*R), ∑ x ∈ box d B, f y x <
      ∑ _y ∈ box d (2*R), gamma d * (box d B).card :=
    sum_lt_sum_of_nonempty hp fun y hy => by
      simpa [f,←sum_filter] using hbad y hy
  rw [sum_comm] at hh
  have he := (sum_le_sum h1).trans_lt hh
  rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul] at he
  have ht : (box d (2*R)).card ≤ (2*2^d)*s.card := by
    calc
      _ ≤ 2^d * (box d R).card := by
        rw [card_box,card_box,←mul_pow]
        exact Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left (2^d) hc]
  have ht' : ((box d (2*R)).card:ℝ) ≤ (2*2^d : ℝ)*s.card := by exact_mod_cast ht
  have hng : 0 ≤ gamma d * (box d B).card := mul_nonneg (gamma_pos _).le (by positivity)
  apply he.not_ge
  refine (mul_le_mul_of_nonneg_right ht' hng).trans ?_
  unfold gamma
  field_simp
  exact le_of_eq (by ring)

/-- Specialization to a cube of equal input and output radii. -/
theorem polynomial_bound (h : External.DiscreteRemez d) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ B : ℕ, 1 ≤ B →
      ∀ S : Finset (Point d), S ⊆ box d B →
      gamma d * (box d B).card ≤ (S.card:ℝ) →
      ∀ m : ℕ, (m:ℝ) ≤ gamma d * B / 2^(d+1) →
      ∀ P : External.Poly d, P.totalDegree ≤ m →
      ∀ H : ℝ, 0 ≤ H → (∀ x ∈ S, |External.eval P x| ≤ H) →
      ∀ x ∈ box d B, |External.eval P x| ≤ exp (D*m)*H := by
  obtain ⟨C,hC,hrem⟩ := h
  have hγ := gamma_pos d
  let A := C / gamma d
  have ha : 0 < A := by unfold A; positivity
  refine ⟨1+A*d,by simp;positivity,fun B hB S hs hc m hm P hP H hH hsmall x hx => ?_⟩
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast hB
  have h0 : (0:ℝ) < B := by linarith
  have hr := hrem B B hB' le_rfl _ hγ (gamma_le _) S
    (by simpa using hs) (by simpa using hc) m hm P
    (fun i => (MvPolynomial.degreeOf_le_totalDegree _ _).trans hP)
    H hsmall (fun i => (x i:ℝ)) (by
      intro i
      have hi : |(x i:ℝ)| ≤ B := by exact_mod_cast abs_le.mpr (mem_box.mp hx i)
      linarith)
  refine hr.trans (mul_le_mul_of_nonneg_right ?_ hH)
  rw [show C*B/(gamma d*B) = A by unfold A;field_simp]
  refine (pow_le_pow_left₀ ha.le (show A ≤ exp A by linarith [add_one_le_exp A]) _).trans ?_
  rw [←exp_nat_mul,exp_le_exp]
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) m]


end CriticalLattice.Tails
