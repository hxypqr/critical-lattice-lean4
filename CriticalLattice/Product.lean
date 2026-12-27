import CriticalLattice.Inverse
import CriticalLattice.Positive

/-! Fixed products of positive filters. Each averaging factor is normalized
to send 1 to 1. This changes neither its kernel nor a sparsity condition. -/
noncomputable section
open Finset Real
open scoped Classical
namespace CriticalLattice.Filtering
abbrev Word (d : ℕ) := List (Generator d)
variable {d : ℕ} {u v : Point d → ℝ} {a b : ℝ}

def applyWord : Word d → Module.End ℝ (Point d → ℝ)
  | [] => LinearMap.id
  | g::P => g.avg.comp (applyWord P)

variable (P Q : Word d)

@[simp] theorem empty (u : Point d → ℝ) : applyWord [] u = u := rfl
@[simp] theorem cons (g : Generator d) (u : Point d → ℝ) :
    applyWord (g::P) u = g.avg (applyWord P u) := rfl

theorem append (u : Point d → ℝ) : applyWord (P++Q) u = applyWord P (applyWord Q u) := by
  induction P with
  | nil => rfl
  | cons g P ih => rw [List.cons_append,cons,ih,cons]

theorem constant (b : ℝ) : applyWord P (fun _ => b) = fun _ => b := by
  induction P with
  | nil => rfl
  | cons g P ih => rw [cons,ih,g.constant]

theorem harmonic (hu : Harmonic u) : Harmonic (applyWord P u) := by
  induction P with
  | nil => exact hu
  | cons g P ih => exact g.harmonic ih

theorem bounded (hu : X a u) : X a (applyWord P u) := by
  induction P with
  | nil => exact hu
  | cons g P ih => exact g.bounded ih

theorem zeroType (hu : ZeroType u) : ZeroType (applyWord P u) :=
  zero_of_X fun _ h => bounded _ (of_zero hu h)

theorem commute_one (g : Generator d) (u : Point d → ℝ) :
    applyWord P (g.avg u) = g.avg (applyWord P u) := by
  induction P with
  | nil => rfl
  | cons h P ih => rw [cons,ih,h.commute,cons]

theorem commute (u : Point d → ℝ) :
    applyWord P (applyWord Q u) = applyWord Q (applyWord P u) := by
  induction Q with
  | nil => rfl
  | cons h Q ih => rw [cons,commute_one,ih,cons]

theorem lower_rate (hu : Harmonic u) (hb : X (cutoff d) u)
    (ha : a ≤ cutoff d) (hv : X a (applyWord P u)) : X a u := by
  induction P with
  | nil => exact hv
  | cons g P ih =>
    exact ih (g.lower_rate (harmonic P hu) (bounded P hb) ha hv)

theorem injective_zero (hd : 0 < d) (hu : Harmonic u) (hz : ZeroType u)
    (hv : applyWord P u = 0) : u = 0 := by
  induction P with
  | nil => exact hv
  | cons g P ih =>
    exact ih (g.kernel (harmonic P hu) le_rfl (of_zero (zeroType P hz) (cutoff_pos hd)) hv)

theorem surjective_zero (hd : 0 < d) (hu : Harmonic u) (hz : ZeroType u) :
    ∃ w, Harmonic w ∧ ZeroType w ∧ applyWord P w = u := by
  induction P generalizing u with
  | nil => exact ⟨u,hu,hz,rfl⟩
  | cons g P ih =>
    have hb := of_zero hz (cutoff_pos hd)
    obtain ⟨w,hw,hz',he⟩ := ih (g.harmonic_inverse hu le_rfl hb) (g.zero_inverse hd hu hz)
    exact ⟨w,hw,hz',by rw [cons,he,g.avg_inverse hu le_rfl hb]⟩

theorem lower_set_one (g : Generator d) (h : SmallLowerSet u b) :
    SmallLowerSet (g.avg u) b := by
  obtain ⟨C,N,hN⟩ := h
  refine ⟨g.steps.card*C*2^K d,N+1,fun R hR => ?_⟩
  let S := (box d (R+1)).filter (fun x => u x < b)
  have hs : S.card ≤ C*(R+1)^K d := hN _ (by omega)
  have hc : Fintype.card {z // z ∈ g.steps} * S.card ≤
      g.steps.card*C*2^K d*R^K d := by
    rw [Fintype.card_coe]
    exact (Nat.mul_le_mul_left _ (hs.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show R+1 ≤ 2*R by omega) _)))).trans_eq
        (by rw [mul_pow]; ring)
  apply le_trans _ hc
  apply Amplification.count_shifted (fun z : {z // z ∈ g.steps} => z.val)
  intro x hx he
  change g.avg u x < b at he
  by_contra! hn
  have ht : ∀ z ∈ g.steps, b ≤ u (x+z) := by
    intro z hz
    exact le_of_not_gt (fun hlt => hn ⟨z,hz⟩
      (mem_filter.mpr ⟨add_box hx (g.unit z hz).in_box,hlt⟩))
  apply he.not_ge
  rw [g.avg_apply,le_div_iff₀ g.card_pos]
  exact le_trans (by rw [sum_const,nsmul_eq_mul,mul_comm]) (sum_le_sum ht)

theorem lower_set (h : SmallLowerSet u b) : SmallLowerSet (applyWord P u) b := by
  induction P with
  | nil => exact h
  | cons g P ih => exact lower_set_one g ih

/-- A constant is recovered from any one product. The other products
give the same constant by commutativity and preservation of constants. -/
theorem agree (hp : ∃ c : ℝ, applyWord P u = fun _ => c)
    (hq : ∃ c : ℝ, applyWord Q u = fun _ => c) :
    applyWord P u = applyWord Q u := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hq
  have he := commute Q P u
  rw [ha,hb,constant,constant] at he
  exact ha.trans (he.trans hb.symm)

end CriticalLattice.Filtering
