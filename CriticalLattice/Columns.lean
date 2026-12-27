import CriticalLattice.Harmonic

/-! A local obstruction to carrying a harmonic function on an affine flat. -/
noncomputable section
namespace CriticalLattice
open Finset Module
open scoped Classical

variable {d r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Euclid (d : ℕ) := Fin d → ℝ
abbrev Normals (d r : ℕ) := Euclid d →ₗ[ℝ] Euclid r

def realPoint (x : Point d) : Euclid d := fun j => x j
def e (i : Fin d) : Euclid d := Pi.single i 1

@[simp] theorem realPoint_add (x y : Point d) : realPoint (x+y) = realPoint x + realPoint y := by
  funext j
  simp [realPoint]
@[simp] theorem realPoint_sub (x y : Point d) : realPoint (x-y) = realPoint x - realPoint y := by
  funext j
  simp [realPoint]
@[simp] theorem realPoint_axis (i : Fin d) : realPoint (axis i) = e i := by
  funext j
  simp [e, realPoint, axis, Pi.single_apply]

theorem e_ne_zero (i : Fin d) : e i ≠ 0 := by
  intro h
  simpa [e] using congrFun h i

theorem e_ne_neg (i j : Fin d) : e i ≠ -e j := by
  intro h
  have hp := congrFun h i
  by_cases he : i = j <;> norm_num [e,he] at hp

theorem e_inj : Function.Injective (e (d:=d)) := by
  intro i j h
  by_contra hij
  simpa [e,Pi.single_apply,hij] using congrFun h i

/-- Elementary pivot normalization of an arbitrary independent family of real normals. -/
theorem normalize (F : Normals d r) (hs : Function.Surjective F) :
    ∃ (T : Euclid r ≃ₗ[ℝ] Euclid r), ∀ i : Fin r, ∃ j : Fin d, T (F (e j)) = e i := by
  have hspan : Submodule.span ℝ (Set.range (F ∘ e)) = ⊤ := by
    have he : e (d:=d) = ⇑(Pi.basisFun ℝ (Fin d)) := by
      funext i
      exact (Pi.basisFun_apply ℝ (Fin d) i).symm
    rw [Set.range_comp, ← LinearMap.map_span, he, Basis.span_eq,
      Submodule.map_top, LinearMap.range_eq_top.mpr hs]
  obtain ⟨s,hs',hspan',hl⟩ := exists_linearIndependent ℝ (Set.range (F ∘ e))
  have hfin : s.Finite := (Set.finite_range _).subset hs'
  letI : Fintype s := hfin.fintype
  let B : Basis s ℝ (Euclid r) := Basis.mk hl (by
    rw [Subtype.range_coe, hspan', hspan])
  have hcard : Fintype.card s = r := by
    rw [← finrank_eq_card_basis B, finrank_pi, Fintype.card_fin]
  let α := Fintype.equivFinOfCardEq hcard
  let b := B.reindex α
  refine ⟨b.equivFun, fun i => ?_⟩
  obtain ⟨j,hj⟩ := hs' (α.symm i).property
  have hj' : F (e j) = b i := by
    dsimp only [b]
    rw [Basis.reindex_apply]
    rw [show B (α.symm i) = (α.symm i).val from Basis.mk_apply _ _ _]
    exact hj
  refine ⟨j,?_⟩
  rw [hj']
  funext l
  rw [Basis.equivFun_self]
  simp [e,Pi.single_apply,eq_comm]

/-- The radius-two constraint is enough, even if nothing is assumed farther away. -/
def LocalFlat (F : Normals d r) (u : Point d → E) (x : Point d) : Prop :=
  ∀ z ∈ box d 2, u (x+z) ≠ 0 → F (realPoint z) = 0

def Repeated (C : Fin d → Euclid r) : Prop :=
  ∀ i, C i ≠ 0 → ∃ j, j ≠ i ∧ (C j = C i ∨ C j = -C i)

variable {u : Point d → E} {x : Point d} {F : Normals d r}

private theorem plus_axis (i : Fin d) : Walk 1 (axis i) := by
  simpa using Walk.nil.step i
private theorem minus_axis (i : Fin d) : Walk 1 (-axis i) := by
  simpa using Walk.nil.back i

theorem free_column (hd : 3 ≤ d) (hu : Harmonic u) (hx : u x ≠ 0) (h : LocalFlat F u x) :
    ∃ i, F (e i) = 0 := by
  by_contra! hh
  have he : (2*(d:ℝ)) • u x = 0 := by
    rw [hu x]
    refine sum_eq_zero (fun i _ => ?_)
    have hp : u (x+axis i) = 0 := by
      by_contra hv
      exact hh i (by simpa using h _ ((plus_axis i).wait.in_box) hv)
    have hm : u (x-axis i) = 0 := by
      by_contra hv
      rw [sub_eq_add_neg] at hv
      have hc := h _ ((minus_axis i).wait.in_box) hv
      have hneg : realPoint (-axis i) = -e i := by
        have h0 : realPoint (0 : Point d) = 0 := by funext; simp [realPoint]
        simpa [h0] using realPoint_sub (0 : Point d) (axis i)
      simp [hneg,hh i] at hc
    simp [hp,hm]
  exact (smul_ne_zero (by
    have : 0 < d := by omega
    positivity) hx) he

theorem repeated_column (hu : Harmonic u) (hx : u x ≠ 0) (h : LocalFlat F u x) :
    Repeated (F ∘ e) := by
  intro i hi
  change F (e i) ≠ 0 at hi
  by_contra! hh
  have hp : u (x+axis i) = 0 := by
    by_contra hv
    exact hi (by simpa using h _ ((plus_axis i).wait.in_box) hv)
  have plus (j : Fin d) : u (x+axis i+axis j) = 0 := by
    by_contra hv
    rw [add_assoc] at hv
    have he := h _ ((plus_axis i).step j).in_box hv
    simp only [realPoint_add, realPoint_axis, map_add] at he
    by_cases hj : j = i
    · subst j
      apply hi
      funext a
      have ha := congrFun he a
      simp only [Pi.add_apply, Pi.zero_apply] at ha ⊢
      linarith
    exact (hh j hj).2 (by rw [eq_neg_iff_add_eq_zero, add_comm]; exact he)
  have minus (j) (hj : j ≠ i) : u (x+axis i-axis j) = 0 := by
    by_contra hv
    rw [add_sub_assoc] at hv
    have he := h _ ((plus_axis i).back j).in_box hv
    simp only [realPoint_sub, realPoint_axis, map_sub] at he
    exact (hh j hj).1 (sub_eq_zero.mp he).symm
  have he := hu (x+axis i)
  rw [hp,smul_zero, sum_eq_single i] at he
  · exact hx (by simpa [plus] using he.symm)
  · intro j _ hj
    simp [plus,minus j hj]
  · simp

end CriticalLattice
