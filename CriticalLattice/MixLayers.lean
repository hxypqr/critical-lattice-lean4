import CriticalLattice.MixLight

/-! Finitely many offsets suffice along a fixed direction whenever its
block averages vanish outside finitely many parallel layers. -/
noncomputable section
open Finset Real
open scoped Classical
namespace CriticalLattice.Filtering
variable {d : ℕ} {u v : Point d → ℝ}

namespace Layer
variable {P : Direction d} {a : Label d} {η : ℝ} {A B : ℕ}
open Filter
variable {n : ℕ} {L : List (Direction d)}


/-- Only translates of directions occurring in the original list are allowed. -/
def Located (L : List (Direction d)) (u : Point d → ℝ) : Prop :=
  ∃ E : Finset (Label d), ∀ x, u x ≠ 0 → ∃ P ∈ L, level P x ∈ E

theorem Located.support (h : Located L u) : PlaneSupported u := by
  obtain ⟨E,hE⟩ := h
  let plane := fun (p : Direction d × Label d) => {p.1.val with level := p.2}
  refine ⟨(L.toFinset ×ˢ E).image plane,fun x hx => ?_⟩
  obtain ⟨P,hP,hx'⟩ := hE x hx
  exact ⟨plane (P,level P x),mem_image.mpr ⟨(P,level P x),
    mem_product.mpr ⟨List.mem_toFinset.mpr hP,hx'⟩,rfl⟩,fun _ => rfl⟩

theorem scarce_mass (P : Direction d) (he : 0 < η) (A : ℕ) (ht : SmallExponentialNorm u) :
    {a | Mass P u η A a}.Finite := by
  apply (light_finite P he A 0 ht).subset
  intro a ha hl
  obtain ⟨N,hN⟩ := ha
  obtain ⟨R,hR,hr⟩ := (hl.and (alongU (eventually_ge_atTop N))).exists
  simp only [pow_zero,mul_one,div_one,one_mul] at hR
  exact hR.not_ge (hN _ hr)

theorem near_good (hd : 3 ≤ d) (hs : Separated d) (P : Direction d)
    (hu : Harmonic u) (ht : SmallExponentialNorm u) :
    {a | Good P a u ∧ ∃ x, level P x = a ∧ u x ≠ 0}.Finite := by
  obtain ⟨η,he,A,hA⟩ := good_mass hd hs
  apply (scarce_mass P he A ht).subset
  rintro a ⟨hg,x,rfl,hx⟩
  exact hA _ _ _ hu hx hg

theorem lift_parallel (hd : 3 ≤ d) (hs : Separated d) (hP : P ∈ L)
    (hu : Harmonic u) (ht : SmallExponentialNorm u)
    (h : ∀ i s, Located [P] ((blockGenerator P i s).avg u)) : Located L u := by
  choose E hE using h
  let T := (univ : Finset (Fin (d-K d))).biUnion fun i =>
    (univ : Finset Bool).biUnion fun s => E i s ∪ (E i s).image (· + delta i s)
  have hf := near_good hd hs P hu ht
  refine ⟨hf.toFinset ∪ T,fun x hx => ⟨P,hP,?_⟩⟩
  by_cases hg : Good P (level P x) u
  · exact mem_union_left _ (hf.mem_toFinset.mpr ⟨hg,x,rfl,hx⟩)
  unfold Good at hg
  push Not at hg
  obtain ⟨i,s,y,hy,hy'⟩ := hg
  obtain ⟨Q,hQ,hz⟩ := hE i s y hy'
  obtain rfl := List.mem_singleton.mp hQ
  refine mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr
    ⟨s,mem_univ _,?_⟩⟩)
  rcases hy with h'|h' <;> rw [← h']
  · exact mem_union_left _ hz
  · exact mem_union_right _ (mem_image_of_mem _ hz)

end Layer

end CriticalLattice.Filtering
