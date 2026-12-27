import CriticalLattice.Charge

/-! Filters for every admissible signed direction. Repetitions caused by
alternative presentations of a direction are retained. -/
noncomputable section
open Finset Real
open scoped Classical
namespace CriticalLattice.Filtering
variable {d : ℕ}

abbrev Direction (d : ℕ) := {P : Plane d // P.Holds 0}

instance : Finite (Direction d) :=
  Finite.of_injective (fun D : Direction d => D.val.signature)
    (fun D E h => Subtype.ext (Plane.determined_at D.property E.property h))

def directions (d : ℕ) : List (Direction d) :=
  letI := Fintype.ofFinite (Direction d)
  Finset.univ.toList

theorem all_directions (P : Direction d) : P ∈ directions d := by
  unfold directions
  simp

def signedStep (P : Direction d) (s : Bool) (i : Fin d) :=
  if (P.val.sign i = 1 ↔ s = true) then axis i else -axis i

theorem signed_inj (P : Direction d) (s : Bool) : Function.Injective (signedStep P s) := by
  intro i j h
  by_contra hne
  have he := congrFun h i
  unfold signedStep at he
  split_ifs at he <;> simp [axis,hne] at he

def blockGenerator (P : Direction d) (i : Fin (d-K d)) (s : Bool) : Generator d where
  steps := (P.val.block i).image (signedStep P s)
  pos := (P.val.block_nonempty i).image _
  unit := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    rw [signedStep]
    split
    · simpa using Walk.nil.step j
    · simpa using Walk.nil.back j

theorem block_formula (P : Direction d) (i : Fin (d-K d)) (s : Bool)
    (u : Point d → ℝ) (x : Point d) :
    (blockGenerator P i s).avg u x =
      (∑ j ∈ P.val.block i, u (x+signedStep P s j)) / (P.val.block i).card := by
  rw [Generator.avg_apply]
  simp only [blockGenerator,card_image_of_injective _ (signed_inj P s),
    sum_image (signed_inj P s).injOn]

def oneRound : List (Direction d) → Set (Word d)
  | [] => {[]}
  | P::L => {w | ∃ (i : Fin (d-K d)) (s : Bool) (v : Word d), v ∈ oneRound L ∧
      w = blockGenerator P i s :: v}

theorem has_round (hd : 3 ≤ d) (L : List (Direction d)) : (oneRound L).Nonempty := by
  induction L with
  | nil => exact ⟨[],rfl⟩
  | cons P L ih =>
    obtain ⟨w,hw⟩ := ih
    let i : Fin (d-K d) := ⟨0,Nat.sub_pos_of_lt (K_lt hd)⟩
    exact ⟨_,i,true,w,hw,rfl⟩

def bank (d : ℕ) := oneRound (directions d)

theorem bank_nonempty (hd : 3 ≤ d) : (bank d).Nonempty := has_round hd _

/-- Harmonic specialization of the amplification step in Section 7.
Only the C generators are needed after eliminating the free-axis generator. -/
def AmplificationInput (d : ℕ) : Prop :=
  ∀ (v : Point d → ℝ) (n : ℕ), 0 < n → Harmonic v → Killed (bank d) n v →
    SmallExponentialNorm v → Amplified v

theorem moving (hd : 3 ≤ d) (hsep : Separated d) (hp : UniformPower (bank d))
    (ha : AmplificationInput d) : MovingLocal d := by
  intro u hu hc
  have hs := small_type hsep hp hu hc
  obtain ⟨n,w,hn,hw,hz,hk⟩ := background (by omega) (bank_nonempty hd) hu hs
  exact ⟨w,hw,hz,ha _ _ hn (hu.sub hw) hk (hc.sub hz)⟩

theorem fixed_level_to_lower {u : Point d → ℝ} {b : ℝ} (hc : SmallLowerSet u b) :
    SmallExponentialLower u := by
  intro ε hε
  obtain ⟨C,N,hN⟩ := hc
  obtain ⟨M,hM⟩ := zeroType_const (d:=d) b ε hε
  refine ⟨C,N+M,fun R hR => le_trans (card_le_card ?_) (hN R (by omega))⟩
  intro x hx
  obtain ⟨hbox,hx⟩ := mem_filter.mp hx
  have h₀ := hM R (by omega) x hbox
  rw [Real.norm_eq_abs,abs_le] at h₀
  exact mem_filter.mpr ⟨hbox,hx.trans_le h₀.1⟩

theorem fixed (hd : 3 ≤ d) (hsep : Separated d) (hp : UniformPower (bank d))
    (ha : AmplificationInput d) (ht : LowerTails d) (hg : Gaussian d) : FixedLocal d := by
  intro u b hu h
  have hc := ht u hu (fixed_level_to_lower h)
  have hs := small_type hsep hp hu hc
  obtain ⟨n,c,hn,hk⟩ := fixed_background (by omega) (bank_nonempty hd) hu hs hg h
  exact ⟨c,ha _ _ hn (hu.sub (harmonic_const c)) hk (hc.sub (zeroType_const c))⟩

theorem both_forward (hd : 3 ≤ d) (hsep : Separated d) (hp : UniformPower (bank d))
    (ha : AmplificationInput d) (ht : LowerTails d) (hg : Gaussian d) :
    RealFixedForward d ∧ RealMovingForward d :=
  ⟨fixed_from_local hd ht (fixed hd hsep hp ha ht hg),moving_from_local ht (moving hd hsep hp ha)⟩

end CriticalLattice.Filtering
