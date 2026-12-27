import CriticalLattice.Union

/-! Signed planes as full-rank real fibres. Translation of decompositions. -/
noncomputable section
namespace CriticalLattice
open Finset
open scoped Classical

variable {d r : ℕ}
namespace Plane

def normals (P : Plane d) : Normals d (d-K d) where
  toFun x i := ∑ j ∈ P.block i, (P.sign j : ℝ)*x j
  map_add' x y := by funext i; simp [mul_add,sum_add_distrib]
  map_smul' t x := by
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem holds_iff (P : Plane d) (x : Point d) :
    P.Holds x ↔ P.normals (realPoint x) = realPoint P.level := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [← Int.cast_inj (α:=ℝ)]
  simp [normals,realPoint]

theorem surjective (P : Plane d) : Function.Surjective P.normals := by
  intro y
  let a := fun k => (P.sign (P.pivot k) : ℝ)*y k
  refine ⟨fun j => ∑ k, if j = P.pivot k then a k else 0,?_⟩
  funext i
  change ∑ j ∈ P.block i, (P.sign j : ℝ) * (∑ k, if j = P.pivot k then a k else 0) = y i
  rw [sum_eq_single_of_mem _ (P.pivot_mem i)]
  · simp only [P.pivot_inj.eq_iff]
    rw [sum_ite_eq, if_pos (mem_univ _)]
    dsimp [a]
    rcases P.unit (P.pivot i) with he|he <;> simp [he]
  · intro j hj hne
    have hh : ∀ k, j ≠ P.pivot k := by
      intro k he
      exact (mem_compl.mp (P.kept_of_other hj hne)) (mem_image.mpr ⟨k,mem_univ k,he.symm⟩)
    simp [hh]

def translate (P : Plane d) (a : Point d) : Plane d :=
  { P with level := fun i => P.level i - ∑ j ∈ P.block i, P.sign j * a j }

theorem translated {P : Plane d} {x a : Point d} (h : P.Holds (x+a)) :
    (P.translate a).Holds x := by
  intro i
  specialize h i
  simp only [translate,eq_sub_iff_add_eq]
  simpa only [Pi.add_apply,mul_add,sum_add_distrib] using h

end Plane

variable {E : Type*} [NormedAddCommGroup E] {u : Point d → E}

def translate (a : Point d) (u : Point d → E) := fun x => u (x+a)

theorem PlaneSupported.translate (hu : PlaneSupported u) (a : Point d) :
    PlaneSupported (CriticalLattice.translate a u) := by
  obtain ⟨ps,hps⟩ := hu
  refine ⟨ps.image (fun P => P.translate a),fun x hx => ?_⟩
  obtain ⟨P,hP,h⟩ := hps _ hx
  exact ⟨P.translate a,mem_image.mpr ⟨P,hP,rfl⟩,P.translated h⟩

theorem ZeroType.translate (hu : ZeroType u) (a : Point d) :
    ZeroType (CriticalLattice.translate a u) := by
  obtain ⟨r,hr⟩ := box_exhaust a
  intro ε hε
  obtain ⟨N,hN⟩ := hu (ε/2) (by positivity)
  refine ⟨N+r,fun R hR x hx => ?_⟩
  refine (hN (R+r) (by omega) _ (add_box hx hr)).trans (Real.exp_le_exp.mpr ?_)
  have hr' : (r:ℝ) ≤ R := by exact_mod_cast (by omega : r ≤ R)
  push_cast
  nlinarith

variable [NormedSpace ℝ E]

theorem Harmonic.translate (hu : Harmonic u) (a : Point d) :
    Harmonic (CriticalLattice.translate a u) := by
  intro x
  unfold CriticalLattice.translate
  rw [hu]
  refine sum_congr rfl fun i _ => ?_
  rw [add_right_comm x a, sub_add_eq_add_sub]

theorem period_inherited {w v : Point d → E} (hd : 3 ≤ d) (hw : Harmonic w)
    (hz : ZeroType w) (hv : PlaneSupported v) (a : Point d)
    (hp : translate a (w+v) = w+v) : translate a w = w ∧ translate a v = v :=
  decomposition_unique hd (hw.translate a) hw (hz.translate a) hz (hv.translate a) hv hp

end CriticalLattice
