import CriticalLattice.MixLight

/-!
# First-order peeling for arbitrary lists of directions

A factor can be removed at any position, keeping harmonicity and the
two-sided tail estimate. The list records repetitions, hence also powers.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace CriticalLattice.Filtering
variable {d : ℕ} {u v : Point d → ℝ}

namespace Layer
variable {P : Direction d} {a : Label d} {η : ℝ} {A B : ℕ}
open Filter
variable {n : ℕ} {L : List (Direction d)}


def Round (L : List (Direction d)) (u : Point d → ℝ) : Prop :=
  ∀ w ∈ oneRound L, applyWord w u = 0

theorem round_cons {P : Direction d} :
    Round (P :: L) u ↔ ∀ i s, Round L ((blockGenerator P i s).avg u) := by
  constructor
  · intro h i s w hw
    rw [commute_one]
    exact h _ ⟨i,s,w,hw,rfl⟩
  · intro h w hw
    obtain ⟨i,s,w,hw,rfl⟩ := hw
    rw [cons,← commute_one]
    exact h i s w hw

theorem Round.delete (J M : List (Direction d)) (h : Round (J ++ P :: M) u)
    (i : Fin (d-K d)) (s : Bool) : Round (J ++ M) ((blockGenerator P i s).avg u) := by
  induction J generalizing u with
  | nil => exact round_cons.mp h i s
  | cons Q J ih =>
    apply round_cons.mpr
    intro j t
    rw [Generator.commute]
    exact ih (round_cons.mp h j t)

theorem split_round (J M : List (Direction d)) {w : Word d}
    (h : w ∈ oneRound (J ++ M)) :
    ∃ a ∈ oneRound J, ∃ b ∈ oneRound M, w = a ++ b := by
  induction J generalizing w with
  | nil => exact ⟨[],rfl,w,h,rfl⟩
  | cons Q J ih =>
    obtain ⟨i,s,v,hv,rfl⟩ := h
    obtain ⟨a,ha,b,hb,rfl⟩ := ih hv
    exact ⟨_,⟨i,s,a,ha,rfl⟩,b,hb,rfl⟩

theorem unroll {w : Word d} (h : w ∈ oneRound (List.replicate n L).flatten) :
    Power (oneRound L) n w := by
  induction n generalizing w with
  | zero => exact h
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons] at h
    obtain ⟨a,ha,b,hb,rfl⟩ := split_round _ _ h
    exact ⟨a,ha,b,ih hb,rfl⟩

theorem average_tail (g : Generator d) (h : SmallExponentialNorm u) :
    SmallExponentialNorm (g.avg u) := by
  intro ε hε
  obtain ⟨C,N,hN⟩ := h (ε/2) (by positivity)
  refine ⟨g.steps.card*C*2^K d,N+1,fun R hR => ?_⟩
  let S := largeSites u (ε/2) (2*R)
  have hs : S.card ≤ C*(2*R)^K d := hN _ (by omega)
  have hc : Fintype.card {z // z ∈ g.steps} * S.card ≤
      g.steps.card*C*2^K d*R^K d := by
    rw [Fintype.card_coe]
    exact (Nat.mul_le_mul_left _ hs).trans_eq (by rw [mul_pow]; ring)
  apply le_trans _ hc
  apply Amplification.count_shifted (fun z : {z // z ∈ g.steps} => z.val)
  intro x hx he
  change exp (ε*R) < ‖g.avg u x‖ at he
  rw [Real.norm_eq_abs] at he
  by_contra! hn
  apply he.not_ge
  apply g.large
  intro z hz
  by_contra! hlt
  apply hn ⟨z,hz⟩
  apply mem_filter.mpr
  refine ⟨box_mono (by omega) (add_box hx (g.unit z hz).in_box),?_⟩
  rw [Real.norm_eq_abs,show ε / 2 * ((2*R:ℕ):ℝ) = ε * R by push_cast; ring]
  exact hlt

end Layer

end CriticalLattice.Filtering
