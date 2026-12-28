import CriticalLattice.MixLayers
import CriticalLattice.MixRound

/-! Reduction to a genuinely mixed exterior problem. The remaining step
only concerns functions whose individual block averages have already
been localized, with the chosen occurrence removed. -/
noncomputable section
open Finset Real
open scoped Classical
namespace CriticalLattice.Filtering
variable {d : ℕ} {u v : Point d → ℝ}

namespace Layer
variable {P : Direction d} {a : Label d} {η : ℝ} {A B : ℕ}
open Filter
variable {n : ℕ} {L : List (Direction d)}


def Peeled (L : List (Direction d)) (u : Point d → ℝ) : Prop :=
  ∀ (J M : List (Direction d)) (P : Direction d), L = J ++ P :: M →
    ∀ i s, Located (J ++ M) ((blockGenerator P i s).avg u)

def Transverse (L : List (Direction d)) (u : Point d → ℝ) : Prop :=
  ∀ P ∈ L, ∃ i s, ¬ Located [P] ((blockGenerator P i s).avg u)

/-- This is an outstanding internal lemma of Section 7. -/
def MixedStep (d : ℕ) : Prop :=
  ∀ L : List (Direction d), ∀ u : Point d → ℝ, Harmonic u → SmallExponentialNorm u →
    Round L u → Peeled L u → Transverse L u →
    (∃ P ∈ L, ∃ Q ∈ L, P ≠ Q) → Located L u

theorem Located.mono {J : List (Direction d)} (h : Located J u)
    (hsub : ∀ P ∈ J, P ∈ L) : Located L u := by
  obtain ⟨E,hE⟩ := h
  refine ⟨E,fun x hx => ?_⟩
  obtain ⟨P,hP,hh⟩ := hE x hx
  exact ⟨P,hsub P hP,hh⟩

theorem mixed_cover (hd : 3 ≤ d) (hs : Separated d) (hm : MixedStep d)
    (hu : Harmonic u) (ht : SmallExponentialNorm u) (hr : Round L u) :
    Located L u := by
  induction L using (measure (fun l : List (Direction d) => l.length)).wf.induction generalizing u with
  | _ L ih =>
    have hp : Peeled L u := by
      intro J M P hL i s
      subst L
      exact ih (J++M) (show (J++M).length < (J++P::M).length by simp) ((blockGenerator P i s).harmonic hu)
        (average_tail _ ht) (Round.delete J M hr i s)
    by_cases h : Transverse L u
    · cases L with
      | nil =>
        have hz : u = 0 := hr [] rfl
        exact ⟨∅,fun x hx => (hx (congrFun hz x)).elim⟩
      | cons P M =>
        apply hm _ u hu ht hr hp h
        obtain ⟨i,s,hi⟩ := h P (by simp)
        refine ⟨P,by simp,?_⟩
        by_contra! hx
        exact hi ((hp [] M P rfl i s).mono (fun Q hQ =>
          List.mem_singleton.mpr (hx Q (List.mem_cons_of_mem _ hQ)).symm))
    · unfold Transverse at h
      push Not at h
      obtain ⟨P,hP,h⟩ := h
      exact lift_parallel hd hs hP hu ht h

theorem residual (hd : 3 ≤ d) (hs : Separated d) (hm : MixedStep d)
    (hu : Harmonic u) (ht : SmallExponentialNorm u) (hk : Killed (bank d) n u) :
    PlaneSupported u := by
  apply Located.support (L := (List.replicate n (directions d)).flatten)
  exact mixed_cover hd hs hm hu ht (fun w hw => hk _ (unroll hw))

end Layer

end CriticalLattice.Filtering
