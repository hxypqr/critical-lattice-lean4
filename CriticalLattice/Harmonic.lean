import CriticalLattice.Geometry

/-! A uniform-hole principle for subexponential harmonic functions. -/
noncomputable section
namespace CriticalLattice

open Finset
open scoped Classical

variable {d n m R : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def axis (i : Fin d) : Point d := Pi.single i 1

def Harmonic (u : Point d → E) : Prop :=
  ∀ x, ((2:ℝ) * d) • u x = ∑ i : Fin d, (u (x + axis i) + u (x - axis i))

def ZeroType (u : Point d → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℕ, ∀ R ≥ R₀, ∀ x ∈ box d R, ‖u x‖ ≤ Real.exp (ε*R)

def PlaneSupported (u : Point d → E) : Prop :=
  ∃ ps : Finset (Plane d), ∀ x, u x ≠ 0 → Covered ps x

def SparseHarmonic (u : Point d → E) : Prop := Harmonic u ∧ PlaneSupported u

lemma Harmonic.sub {u v : Point d → E} (hu : Harmonic u) (hv : Harmonic v) :
    Harmonic (u-v) := by
  intro x
  simp only [Pi.sub_apply, smul_sub, hu x, hv x, ← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => by abel)

lemma Harmonic.add {u v : Point d → E} (hu : Harmonic u) (hv : Harmonic v) :
    Harmonic (u+v) := by
  intro x
  simp only [Pi.add_apply, smul_add, hu x, hv x, ← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by abel)

lemma harmonic_const (c : E) : Harmonic (fun _ : Point d => c) := by
  intro x
  rw [sum_const, card_univ, Fintype.card_fin, mul_comm, mul_smul, two_smul, Nat.cast_smul_eq_nsmul]

omit [NormedSpace ℝ E] in
lemma PlaneSupported.sub {u v : Point d → E} (hu : PlaneSupported u) (hv : PlaneSupported v) :
    PlaneSupported (u-v) := by
  obtain ⟨p,hp⟩ := hu
  obtain ⟨q,hq⟩ := hv
  refine ⟨p ∪ q, fun x hx => ?_⟩
  by_cases h : u x = 0
  · obtain ⟨P,hP,h'⟩ := hq x (by intro h'; apply hx; simp [h,h'])
    exact ⟨P,mem_union_right _ hP,h'⟩
  · obtain ⟨P,hP,h'⟩ := hp x h
    exact ⟨P,mem_union_left _ hP,h'⟩

omit [NormedSpace ℝ E] in
lemma zeroType_const (c : E) : ZeroType (fun _ : Point d => c) := by
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (‖c‖ / ε)
  refine ⟨N,fun R hR _ _ => ?_⟩
  have h : ‖c‖ < (R:ℝ)*ε :=
    (div_lt_iff₀ hε).mp (hN.trans_le (Nat.cast_le.mpr hR))
  linarith [Real.add_one_le_exp (ε*R)]

omit [NormedSpace ℝ E] in
lemma ZeroType.sub {u v : Point d → E} (hu : ZeroType u) (hv : ZeroType v) :
    ZeroType (u-v) := by
  intro ε hε
  obtain ⟨A,hA⟩ := hu (ε/2) (by positivity)
  obtain ⟨B,hB⟩ := hv (ε/2) (by positivity)
  obtain ⟨C,hC⟩ := exists_nat_gt (1/(ε/2))
  refine ⟨A+B+C, fun R hR x hx => ?_⟩
  let t := ε/2 * R
  have h₁ : 1 < (R:ℝ)*(ε/2) :=
    (div_lt_iff₀ (by positivity : 0 < ε/2)).mp (hC.trans_le (Nat.cast_le.mpr (by omega)))
  have h₂ : 2 ≤ Real.exp t := by
    unfold t
    linarith [Real.add_one_le_exp (ε/2*R)]
  calc
    ‖(u-v) x‖ ≤ ‖u x‖ + ‖v x‖ := norm_sub_le _ _
    _ ≤ Real.exp t + Real.exp t := add_le_add (hA R (by omega) x hx) (hB R (by omega) x hx)
    _ ≤ Real.exp t * Real.exp t := by
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_right h₂ (Real.exp_pos t).le
    _ = Real.exp (ε*R) := by rw [← Real.exp_add]; congr 1; unfold t; ring

/-- Signed unit steps and waiting steps. -/
inductive Walk {d : ℕ} : ℕ → Point d → Prop
  | nil : Walk 0 0
  | step {n z} (w : Walk n z) (i : Fin d) : Walk (n+1) (z + axis i)
  | back {n z} (w : Walk n z) (i : Fin d) : Walk (n+1) (z - axis i)
  | wait {n z} (w : Walk n z) : Walk (n+1) z

namespace Walk

theorem in_box {z : Point d} (w : Walk n z) : z ∈ box d n := by
  have hp (i : Fin d) : axis i ∈ box d 1 := by
    rw [mem_box]
    intro j
    simp only [axis, Pi.single_apply]
    split <;> norm_num
  have hn (i : Fin d) : -axis i ∈ box d 1 := by
    rw [mem_box]
    intro j
    simp only [axis, Pi.neg_apply, Pi.single_apply]
    split <;> norm_num
  induction w with
  | nil => simp
  | step _ i ih => exact add_box ih (hp i)
  | back _ i ih => rw [sub_eq_add_neg]; exact add_box ih (hn i)
  | wait _ ih => exact box_mono (Nat.le_succ _) ih

theorem mono {z : Point d} (w : Walk n z) (h : n ≤ m) : Walk m z := by
  induction m, h using Nat.le_induction with
  | base => exact w
  | succ _ _ ih => exact ih.wait

theorem concat {x z : Point d} (w : Walk n x) (v : Walk m z) :
    Walk (n+m) (x+z) := by
  induction v with
  | nil => simpa
  | step _ i ih => rw [← Nat.add_assoc, ← add_assoc x]; exact ih.step i
  | back _ i ih => rw [← add_sub_assoc, ← Nat.add_assoc]; exact ih.back i
  | wait _ ih => rw [← Nat.add_assoc]; exact ih.wait

theorem single (i : Fin d) (a : ℤ) : ∃ n, Walk n (Pi.single i a : Point d) := by
  induction a using Int.induction_on with
  | zero => exact ⟨0, by simpa using (nil (d:=d))⟩
  | succ a ih =>
    obtain ⟨n,w⟩ := ih
    exact ⟨n+1, by simpa [axis, Pi.single_add] using w.step i⟩
  | pred a ih =>
    obtain ⟨n,w⟩ := ih
    exact ⟨n+1, by simpa [axis, Pi.single_sub] using w.back i⟩

theorem exists_walk (z : Point d) : ∃ n, Walk n z := by
  have aux (s : Finset (Fin d)) : ∃ n, Walk n (∑ i ∈ s, (Pi.single i (z i) : Point d)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simpa using (nil (d:=d))⟩
    | @insert i s hi ih =>
      obtain ⟨n,w⟩ := single i (z i)
      obtain ⟨m,v⟩ := ih
      rw [sum_insert hi]
      exact ⟨n+m,w.concat v⟩
  have he : ∑ i, (Pi.single i (z i) : Point d) = z := by
    funext i
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single i z
  simpa only [he] using aux univ

theorem uniform (s : Finset (Point d)) : ∃ n > 0, ∀ z ∈ s, Walk n z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simp⟩
  | @insert z s _ ih =>
    obtain ⟨n,h₁,w⟩ := ih
    obtain ⟨m,v⟩ := exists_walk z
    refine ⟨n+m,by omega,fun a ha => ?_⟩
    rcases mem_insert.mp ha with rfl|ha
    · exact v.mono (by omega)
    exact (w a ha).mono (by omega)

end Walk

end CriticalLattice
