import CriticalLattice.Affine

/-! Classification on *any finite collection of parallel layers*, under an
arbitrary positive power of the nearest-neighbour Laplacian. -/
noncomputable section
namespace CriticalLattice

open Finset Translation
open scoped Classical
variable {d n r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Step (d : ℕ) := Option (Fin d ⊕ Fin d)

def shift : Step d → Point d
  | none => 0
  | some (.inl i) => axis i
  | some (.inr i) => -axis i

def weight : Step d → ℝ
  | none => -(2*d)
  | some _ => 1

def lap := op (shift (d:=d)) weight univ (E:=E)

theorem lap_zero_iff (u : Point d → E) : lap u = 0 ↔ Harmonic u := by
  rw [funext_iff]
  apply forall_congr'
  intro x
  simp only [lap, op, Fintype.sum_option, Fintype.sum_sum_type, weight, shift,
    add_zero, one_smul, sub_eq_add_neg, neg_smul,Pi.zero_apply, sum_add_distrib]
  rw [neg_add_eq_zero]

variable {u : Point d → E}

def project (F : Normals d r) : Point d →+ Lex (Euclid r) where
  toFun x := toLex (F (realPoint x))
  map_zero' := by
    have h : realPoint (0 : Point d) = 0 := by funext i; simp [realPoint]
    rw [h,map_zero]; rfl
  map_add' x y := by rw [realPoint_add,map_add,toLex_add]

theorem step_duplicates (hd : 3 ≤ d) (F : Normals d r)
    (h : lap^[n] u = 0) (hu : u ≠ 0)
    (S : Finset (Lex (Euclid r))) (hS : Layers (project F) u S) (i : Step d) :
    ∃ j, j ≠ i ∧ project F (shift j) = project F (shift i) := by
  unfold lap at h
  obtain ⟨v,T,hv,hl,ho⟩ := last_iterate h hu S hS
  have hc : ∀ j ∈ univ, weight (d:=d) j ≠ 0 := by
    intro j _
    have hd' : 0 < d := by omega
    cases j <;> simp [weight,hd'.ne']
  obtain ⟨j,_,hj⟩ := repeated_shift T hl hv ho hc i (mem_univ i)
  exact ⟨j,hj⟩

@[simp] lemma project_axis (F : Normals d r) (i : Fin d) :
    project F (axis i) = toLex (F (e i)) := by
  change toLex (F (realPoint _)) = _
  rw [realPoint_axis]

theorem duplicate_columns (hd : 3 ≤ d) (F : Normals d r)
    (h : lap^[n] u = 0) (hu : u ≠ 0)
    (S : Finset (Lex (Euclid r))) (hS : Layers (project F) u S) :
    Repeated (F ∘ e) ∧ ∃ i, F (e i) = 0 := by
  have hdub := step_duplicates hd F h hu S hS
  constructor
  · intro i hi
    change F (e i) ≠ 0 at hi
    obtain ⟨j,hne,hj⟩ := hdub (some (.inl i))
    rcases j with _|⟨j|j⟩
    · exact (hi (by simpa [shift] using hj.symm)).elim
    · exact ⟨j,fun he => hne (by rw [he]),Or.inl (by simpa [shift] using hj)⟩
    · have he : -F (e j) = F (e i) := by simpa [shift, ← toLex_neg] using hj
      have hji : j ≠ i := by
        rintro rfl
        apply hi
        funext a
        have ha := congrFun he a
        simp only [Pi.neg_apply,Pi.zero_apply] at ha ⊢
        linarith
      exact ⟨j,hji,Or.inr (neg_eq_iff_eq_neg.mp he)⟩
  · obtain ⟨j,hne,hj⟩ := hdub none
    rcases j with _|⟨j|j⟩
    · exact (hne rfl).elim
    · exact ⟨j,by simpa [shift] using hj⟩
    · exact ⟨j,by simpa [shift] using hj⟩

/-- A power of the discrete Laplacian cannot support a nonzero solution
in finitely many parallel flats of subcritical dimension. At critical
dimension every parallel lattice fibre has signed pair/triple geometry. -/
theorem parallel_inverse (hd : 3 ≤ d) (F : Normals d r) (hs : Function.Surjective F)
    (hr : d-K d ≤ r) (h : lap^[n] u = 0) (hu : u ≠ 0)
    (S : Finset (Euclid r)) (hS : ∀ x, u x ≠ 0 → F (realPoint x) ∈ S) :
    r = d-K d ∧ ∀ x : Point d,
      ∃ P : Plane d, ∀ y : Point d, F (realPoint y) = F (realPoint x) ↔ P.Holds y := by
  obtain ⟨T,hT⟩ := normalize F hs
  let G := T.toLinearMap.comp F
  have hl : Layers (project G) u (S.image (fun z => toLex (T z))) :=
    fun x hx => mem_image.mpr ⟨F (realPoint x),hS x hx,rfl⟩
  have hc : Packing.ClassData (G ∘ e) := ⟨hT,duplicate_columns hd G h hu _ hl⟩
  have he : r = d-K d := Nat.le_antisymm (Packing.rank_bound hc) hr
  subst r
  refine ⟨rfl,fun x => ?_⟩
  obtain ⟨P,hP⟩ := Packing.signed_level _ hc x
  refine ⟨P,fun y => ?_⟩
  rw [← hP y]
  exact T.injective.eq_iff.symm

end CriticalLattice
