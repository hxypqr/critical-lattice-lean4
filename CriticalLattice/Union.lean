import CriticalLattice.Parallel

/-! Exact reduction of *arbitrary* affine covers to the admitted signed planes. -/
noncomputable section
namespace CriticalLattice
open Finset Translation
open scoped Classical

variable {d n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Affine equations of full normal rank, with at most K free parameters.
The rank and orientation can vary across one family. -/
structure Carrier (d : ℕ) where
  rank : ℕ
  bound : d - K d ≤ rank
  F : Normals d rank
  independent : Function.Surjective F
  level : Euclid rank

namespace Carrier

def Holds (A : Carrier d) (y : Point d) := A.F (realPoint y) = A.level

def Good (A : Carrier d) : Prop :=
  A.rank = d-K d ∧ ∃ P : Plane d, ∀ y, A.Holds y ↔ P.Holds y

def coord (A : Carrier d) (i : Fin A.rank) : Point d →+ ℝ where
  toFun z := A.F (realPoint z) i
  map_zero' := by
    have h : realPoint (0 : Point d) = 0 := by funext i;simp [realPoint]
    rw [h,map_zero];rfl
  map_add' x y := by rw [realPoint_add,map_add];rfl

variable {u : Point d → E} {x : Point d}

theorem single (hd : 3 ≤ d) (A : Carrier d) (hu : lap^[n] u = 0)
    (hx : u x ≠ 0) (hc : ∀ y, u y ≠ 0 → A.Holds y) : A.Good := by
  have h : u ≠ 0 := fun h => hx (congrFun h x)
  obtain ⟨hr,hP⟩ := parallel_inverse hd A.F A.independent A.bound hu h {A.level}
    (fun y hy => mem_singleton.mpr (hc y hy))
  obtain ⟨P,hP⟩ := hP x
  have he : A.F (realPoint x) = A.level := hc x hx
  rw [he] at hP
  exact ⟨hr,P,hP⟩

/-- Remove one carrier by multiplication, preserving a chosen nonzero site.
The cost is one additional power of the Laplacian. -/
theorem erase (s : Finset (Carrier d)) (hu : lap^[n] u = 0) (hx : u x ≠ 0)
    (hc : ∀ y, u y ≠ 0 → ∃ A ∈ s, A.Holds y) (A : Carrier d) (ha : ¬ A.Holds x) :
    ∃ v : Point d → E, lap^[n+1] v = 0 ∧ v x ≠ 0 ∧
    ∀ y, v y ≠ 0 → ∃ B ∈ s.erase A, B.Holds y := by
  obtain ⟨i,hi⟩ : ∃ i, A.F (realPoint x) i ≠ A.level i := by
    by_contra! hh
    exact ha (funext hh)
  refine ⟨mult (A.coord i) (A.level i) u, mult_power hu _ _, smul_ne_zero (sub_ne_zero.mpr hi) hx,?_⟩
  intro y hy
  obtain ⟨B,hB,hBy⟩ := hc y (by intro he;exact hy (by simp [mult,he]))
  refine ⟨B,mem_erase.mpr ⟨?_,hB⟩,hBy⟩
  intro he
  subst B
  have h₀ : A.coord i y = A.level i := congrFun hBy i
  exact hy (by simp [mult,h₀])

/-- At every nonzero point, at least one *original* carrier admits the signed
plane representation. Thus no translations or enlarged cover are needed. -/
theorem good_through (hd : 3 ≤ d) (s : Finset (Carrier d)) (hu : lap^[n] u = 0)
    (hx : u x ≠ 0) (hc : ∀ y, u y ≠ 0 → ∃ A ∈ s, A.Holds y) :
    ∃ A ∈ s, A.Good ∧ A.Holds x := by
  induction s using Finset.strongInductionOn generalizing n u x with
  | _ s ih =>
    by_cases hall : ∀ A ∈ s, A.Holds x
    · obtain ⟨A,ha,hax⟩ := hc x hx
      by_cases hs : ∀ y, u y ≠ 0 → A.Holds y
      · exact ⟨A,ha,single hd A hu hx hs,hax⟩
      push Not at hs
      obtain ⟨y,hy,hay⟩ := hs
      obtain ⟨v,hv,hvy,hcv⟩ := erase s hu hy hc A hay
      obtain ⟨B,hB,hg,_⟩ := ih _ (erase_ssubset ha) hv hvy hcv
      exact ⟨B,(mem_erase.mp hB).2,hg,hall B (mem_erase.mp hB).2⟩
    · push Not at hall
      obtain ⟨A,ha,hax⟩ := hall
      obtain ⟨v,hv,hvx,hcv⟩ := erase s hu hx hc A hax
      obtain ⟨B,hB,hg,hBx⟩ := ih _ (erase_ssubset ha) hv hvx hcv
      exact ⟨B,(mem_erase.mp hB).2,hg,hBx⟩

end Carrier

variable {u : Point d → E}

/-- Any finite cover by arbitrary real affine flats of dimension at most K
can be replaced by at most as many signed pair/triple planes. -/
theorem finite_affine_inverse (hd : 3 ≤ d) (s : Finset (Carrier d))
    (hu : lap^[n] u = 0) (hc : ∀ y, u y ≠ 0 → ∃ A ∈ s, A.Holds y) :
    ∃ ps : Finset (Plane d), ps.card ≤ s.card ∧ ∀ y, u y ≠ 0 → Covered ps y := by
  let t := s.filter Carrier.Good
  have hs : ∀ A : ↥t, ∃ P : Plane d, ∀ y, A.val.Holds y ↔ P.Holds y :=
    fun A => (mem_filter.mp A.property).2.2
  choose P hP using hs
  refine ⟨t.attach.image P,?_,fun y hy => ?_⟩
  · exact card_image_le.trans (by rw [card_attach];exact card_filter_le _ _)
  obtain ⟨A,ha,hg,hay⟩ := Carrier.good_through hd s hu hy hc
  let B : ↥t := ⟨A,mem_filter.mpr ⟨ha,hg⟩⟩
  exact ⟨P B,mem_image.mpr ⟨B,mem_attach _ B,rfl⟩,(hP B y).mp hay⟩

theorem sparse_of_affine_cover (hd : 3 ≤ d) (s : Finset (Carrier d)) (hu : Harmonic u)
    (hc : ∀ y, u y ≠ 0 → ∃ A ∈ s, A.Holds y) : SparseHarmonic u := by
  have he : lap^[1] u = 0 := (lap_zero_iff u).mpr hu
  obtain ⟨ps,_,hp⟩ := finite_affine_inverse hd s he hc
  exact ⟨hu,ps,hp⟩

theorem subcritical_vanish (hd : 3 ≤ d) (s : Finset (Carrier d))
    (hu : lap^[n] u = 0) (hc : ∀ y, u y ≠ 0 → ∃ A ∈ s, A.Holds y)
    (hsmall : ∀ A ∈ s, d - K d < A.rank) : u = 0 := by
  funext x
  by_contra hx
  obtain ⟨A,ha,hg,_⟩ := Carrier.good_through hd s hu hx hc
  exact (hsmall A ha).ne hg.1.symm

end CriticalLattice
