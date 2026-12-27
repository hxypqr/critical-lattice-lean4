import CriticalLattice.Product

/-! A single order works at every small exponential rate. -/
noncomputable section
open Real
namespace CriticalLattice.Filtering

variable {d : ℕ}

def Power (B : Set (Word d)) : ℕ → Word d → Prop
  | 0, P => P = []
  | n+1, P => ∃ Q ∈ B, ∃ R, Power B n R ∧ P = Q ++ R

variable {B : Set (Word d)} {n m : ℕ} {P Q : Word d} {u : Point d → ℝ}

theorem power_nonempty (hb : B.Nonempty) (n : ℕ) : ∃ P, Power B n P := by
  obtain ⟨Q,hQ⟩ := hb
  induction n with
  | zero => exact ⟨[],rfl⟩
  | succ n ih =>
    obtain ⟨R,hR⟩ := ih
    exact ⟨Q++R,Q,hQ,R,hR,rfl⟩

theorem Power.append (hp : Power B n P) (hq : Power B m Q) : Power B (n+m) (P++Q) := by
  induction n generalizing P with
  | zero =>
    rw [Power] at hp
    simpa [hp] using hq
  | succ n ih =>
    obtain ⟨W,hW,R,hR,rfl⟩ := hp
    rw [Nat.succ_add]
    exact ⟨W,hW,R++Q,ih hR,List.append_assoc ..⟩

theorem Power.split (hp : Power B (n+m) P) :
    ∃ Q R, Power B n Q ∧ Power B m R ∧ P = Q ++ R := by
  induction n generalizing P with
  | zero =>
    rw [Nat.zero_add] at hp
    exact ⟨[],P,rfl,hp,rfl⟩
  | succ n ih =>
    rw [Nat.succ_add] at hp
    obtain ⟨W,hW,S,hS,rfl⟩ := hp
    obtain ⟨Q,R,hQ,hR,rfl⟩ := ih hS
    exact ⟨W++Q,R,⟨W,hW,Q,hQ,rfl⟩,hR,(List.append_assoc ..).symm⟩

def Killed (B : Set (Word d)) (n : ℕ) (u : Point d → ℝ) :=
  ∀ P, Power B n P → applyWord P u = 0

def SmallType (B : Set (Word d)) (u : Point d → ℝ) :=
  ∀ a : ℝ, 0 < a → a < 1 → ∃ n : ℕ, 0 < n ∧ ∀ P, Power B n P → X a (applyWord P u)

theorem fixed_order (hd : 0 < d) (hb : B.Nonempty) (hu : Harmonic u)
    (hs : SmallType B u) :
    ∃ n : ℕ, 0 < n ∧ ∀ P, Power B n P → ZeroType (applyWord P u) := by
  let b := min (cutoff d) (1/2)
  have hb₀ : 0 < b := lt_min (cutoff_pos hd) (by norm_num)
  have hb₁ : b < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨n,hn,h⟩ := hs b hb₀ hb₁
  refine ⟨n,hn,fun P hp => zero_of_X ?_⟩
  intro a ha
  rcases le_or_gt b a with ha'|ha'
  · exact (h P hp).mono ha'
  obtain ⟨m,_,hm⟩ := hs a ha (ha'.trans hb₁)
  rcases Nat.le_total m n with hmn|hnm
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hmn
    obtain ⟨Q,R,hQ,_,rfl⟩ := hp.split
    rw [append,commute]
    exact bounded R (hm Q hQ)
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hnm
    obtain ⟨Q,hQ⟩ := power_nonempty hb k
    have he := hm (P++Q) (hp.append hQ)
    rw [append,commute] at he
    exact lower_rate Q (harmonic P hu) ((h P hp).mono (min_le_left _ _))
      (ha'.le.trans (min_le_left _ _)) he

theorem background (hd : 0 < d) (hb : B.Nonempty) (hu : Harmonic u) (hs : SmallType B u) :
    ∃ (n : ℕ) (w : Point d → ℝ), 0 < n ∧ Harmonic w ∧ ZeroType w ∧ Killed B n (u-w) := by
  obtain ⟨n,hn,h⟩ := fixed_order hd hb hu hs
  obtain ⟨P,hP⟩ := power_nonempty hb n
  obtain ⟨w,hw,hz,he⟩ := surjective_zero P hd (harmonic P hu) (h P hP)
  refine ⟨n,w,hn,hw,hz,fun Q hQ => ?_⟩
  have hh := harmonic Q (hu.sub hw)
  have hz' : ZeroType (applyWord Q (u-w)) := by
    rw [map_sub]
    exact (h Q hQ).sub (zeroType Q hz)
  apply injective_zero P hd hh hz'
  rw [commute, map_sub,he,sub_self,map_zero]

/-- Section 9 uses zero type for every filtered function. -/
def Gaussian (d : ℕ) : Prop :=
  ∀ (u : Point d → ℝ) (b : ℝ), Harmonic u → ZeroType u → SmallLowerSet u b →
    ∃ c : ℝ, u = fun _ => c

theorem fixed_background (hd : 0 < d) (hb : B.Nonempty) (hu : Harmonic u) (hs : SmallType B u)
    (hg : Gaussian d) {b : ℝ} (hl : SmallLowerSet u b) :
    ∃ (n : ℕ) (c : ℝ), 0 < n ∧ Killed B n (u-fun _ => c) := by
  obtain ⟨n,hn,h⟩ := fixed_order hd hb hu hs
  have hconst (P : Word d) (hp : Power B n P) : ∃ c, applyWord P u = fun _ => c :=
    hg _ _ (harmonic _ hu) (h _ hp) (lower_set _ hl)
  obtain ⟨P,hP⟩ := power_nonempty hb n
  obtain ⟨c,he⟩ := hconst P hP
  refine ⟨n,c,hn,fun Q hQ => ?_⟩
  rw [map_sub,constant,agree Q P (hconst _ hQ) (hconst _ hP),he,sub_self]

end CriticalLattice.Filtering
