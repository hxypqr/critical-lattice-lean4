import CriticalLattice.Lift

/-! Odd-dimensional descent, including the projected triple obstruction. -/
noncomputable section
namespace CriticalLattice
open Finset
open scoped Classical

variable {d r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def insertZero (d : ℕ) : Euclid d →ₗ[ℝ] Euclid (d+1) where
  toFun x := Fin.cons 0 x
  map_add' x y := by funext i;cases i using Fin.cases <;> simp
  map_smul' a x := by funext i;cases i using Fin.cases <;> simp

lemma split_real (x : Euclid (d+1)) :
    x = insertZero d (fun i => x i.succ) + x 0 • e 0 := by
  funext j
  cases j using Fin.cases <;> simp [insertZero,e]

lemma split_point (t : ℤ) (x : Point d) :
    realPoint (put t x) = insertZero d (realPoint x) + (t:ℝ) • e 0 := by
  funext j
  cases j using Fin.cases <;> simp [insertZero,e,realPoint]

lemma surjective_restrict (F : Normals (d+1) r) (hs : Function.Surjective F)
    (h : F (e 0) = 0) : Function.Surjective (F.comp (insertZero d)) := by
  intro y
  obtain ⟨x,rfl⟩ := hs y
  refine ⟨fun i => x i.succ,?_⟩
  have hh := congrArg F (split_real x)
  simp only [map_add,map_smul,h,smul_zero,add_zero] at hh
  exact hh.symm

def projected (ho : Odd d) (P : Plane (d+1)) (hp : P.normals (e 0) = 0) : Carrier d where
  rank := (d+1) - K (d+1)
  bound := by rw [odd_step ho];omega
  F := P.normals.comp (insertZero d)
  independent := surjective_restrict P.normals P.surjective hp
  level := realPoint P.level

lemma vertical (P : Plane (d+1)) (x : Point d) {s t : ℤ} (hne : s ≠ t)
    (hs : P.Holds (put s x)) (ht : P.Holds (put t x)) :
    P.normals (e 0) = 0 := by
  rw [P.holds_iff,split_point,map_add,map_smul] at hs ht
  by_contra h
  have he := add_left_cancel (hs.trans ht.symm)
  exact hne (Int.cast_inj.mp (smul_left_injective ℝ h he))

lemma projected_holds (ho : Odd d) (P : Plane (d+1)) (hp : P.normals (e 0) = 0)
    (x : Point d) (t : ℤ) (h : P.Holds (put t x)) : (projected ho P hp).Holds x := by
  rw [P.holds_iff,split_point,map_add,map_smul,hp,smul_zero,add_zero] at h
  exact h

lemma project_family (ho : Odd d) (ps : Finset (Plane (d+1))) :
    ∃ s : Finset (Carrier d), s.card ≤ ps.card ∧
    ∀ x : Point d, (∀ t : ℤ, Covered ps (put t x)) → ∃ A ∈ s, A.Holds x := by
  let vs := ps.filter (fun P => P.normals (e 0) = 0)
  let π := fun P : ↥vs => projected ho P.val (mem_filter.mp P.property).2
  refine ⟨vs.attach.image π,?_,fun x hx => ?_⟩
  · exact card_image_le.trans (by rw [card_attach];exact card_filter_le _ _)
  have h : ∀ t : ℤ, ∃ P : ↥ps, P.val.Holds (put t x) := by
    intro t
    obtain ⟨P,hP,h⟩ := hx t
    exact ⟨⟨P,hP⟩,h⟩
  choose f hf using h
  obtain ⟨a,b,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have h₀ := vertical (f a).val x hne (hf a) (by rw [he];exact hf b)
  let P : ↥vs := ⟨(f a).val, mem_filter.mpr ⟨(f a).property,h₀⟩⟩
  exact ⟨π P,mem_image.mpr ⟨P,mem_attach _ _,rfl⟩,projected_holds ho _ h₀ x a (hf a)⟩

theorem project_sparse (hd : 3 ≤ d) (ho : Odd d) {u : Point d → E}
    (hu : Harmonic u) (ps : Finset (Plane (d+1)))
    (hs : ∀ y, up u y ≠ 0 → Covered ps y) :
    ∃ qs : Finset (Plane d), qs.card ≤ ps.card ∧ ∀ x, u x ≠ 0 → Covered qs x := by
  obtain ⟨s,hcard,hproj⟩ := project_family ho ps
  have hc : ∀ x, u x ≠ 0 → ∃ A ∈ s, A.Holds x := by
    intro x hx
    exact hproj x (fun t => hs _ (by simpa [up] using hx))
  have he : lap^[1] u = 0 := (lap_zero_iff u).mpr hu
  obtain ⟨qs,hq,hcover⟩ := finite_affine_inverse hd s he hc
  exact ⟨qs,hq.trans hcard,hcover⟩

theorem sparse_up_to_down (hd : 3 ≤ d) (ho : Odd d) {u : Point d → E}
    (hs : SparseHarmonic (up u)) : SparseHarmonic u := by
  obtain ⟨hu,ps,hps⟩ := hs
  have hu' := (harmonic_up_iff u).mp hu
  obtain ⟨qs,_,hq⟩ := project_sparse hd ho hu' ps hps
  exact ⟨hu',qs,hq⟩

theorem decompose_down (hd : 3 ≤ d) (ho : Odd d) {u : Point d → E}
    {v w : Point (d+1) → E} (h : up u = w + v)
    (hw : Harmonic w) (hz : ZeroType w) (hv : SparseHarmonic v) :
    u = down w + down v ∧ Harmonic (down w) ∧
      ZeroType (down w) ∧ SparseHarmonic (down v) := by
  have hp : translate (axis 0) (w+v) = w+v := by
    rw [← h]
    funext y
    simp [translate,up]
  obtain ⟨hw',hv'⟩ := period_inherited (by omega) hw hz hv.2 _ hp
  refine ⟨?_,(harmonic_up_iff _).mp ?_,hz.down,sparse_up_to_down hd ho ?_⟩
  · exact (down_up u).symm.trans (congrArg down h)
  · rw [descends hw'];exact hw
  · rw [descends hv'];exact hv

end CriticalLattice
