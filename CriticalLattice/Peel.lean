import CriticalLattice.Harmonic

/-! A finite-support principle for translation equations. Project the lattice to
an ordered quotient. Every projected shift of a nontrivial relation on a
function with finite projected support occurs at least twice. -/

noncomputable section
namespace CriticalLattice.Translation
open Finset
open scoped Classical

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I H : Type*} [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]

def op (a : I → Point d) (c : I → ℝ) (s : Finset I) (u : Point d → E) : Point d → E :=
  fun x => ∑ i ∈ s, c i • u (x + a i)

variable {a : I → Point d} {c : I → ℝ} {s : Finset I} {u : Point d → E}
  {φ : Point d →+ H}

@[simp] theorem op_zero (a : I → Point d) (c : I → ℝ) (s : Finset I) :
    op a c s (0 : Point d → E) = 0 := by
  funext x
  simp [op]

theorem op_add (a : I → Point d) (c : I → ℝ) (s : Finset I) (u v : Point d → E) :
    op a c s (u+v) = op a c s u + op a c s v := by
  funext x
  simp [op,smul_add,sum_add_distrib]

theorem op_comm (a b : I → Point d) (c f : I → ℝ) (s t : Finset I) :
    Function.Commute (op a c s (E:=E)) (op b f t) := by
  intro u
  funext x
  simp only [op,smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [smul_comm,add_right_comm]

theorem op_split (a : I → Point d) (c : I → ℝ) (s : Finset I)
    (p : I → Prop) [DecidablePred p] (u : Point d → E) (x : Point d) :
    op a c (s.filter p) u x + op a c (s.filter (fun i => ¬p i)) u x = op a c s u x :=
  sum_filter_add_sum_filter_not s p _

def Layers (φ : Point d →+ H) (u : Point d → E) (S : Finset H) : Prop :=
  ∀ x, u x ≠ 0 → φ x ∈ S

omit [IsOrderedAddMonoid H] in
theorem layers_op (φ : Point d →+ H) {S : Finset H}
    (h : Layers φ u S) (a : I → Point d) (c : I → ℝ) (s : Finset I) :
    ∃ T, Layers φ (op a c s u) T := by
  refine ⟨(S ×ˢ s).image (fun p => p.1 - φ (a p.2)), fun x hx => ?_⟩
  obtain ⟨i,hi,hne⟩ := exists_ne_zero_of_sum_ne_zero hx
  have ht := h (x+a i) (by intro he; exact hne (by rw [he,smul_zero]))
  exact mem_image.mpr ⟨(φ (x+a i),i),mem_product.mpr ⟨ht,hi⟩,by simp⟩

/-- Normalize the largest shift to height zero and apply its block. This
preserves the equation, and kills the lowest occupied layer. -/
lemma peel_top {k : I} (_hk : k ∈ s) (hm : ∀ i ∈ s, φ (a i) ≤ φ (a k))
    (S : Finset H) (hl : Layers φ u S) (hu : u ≠ 0) (he : op a c s u = 0) :
    ∃ v : Point d → E, v ≠ 0 ∧ Layers φ v S ∧ op a c s v = 0 ∧
      op a c (s.filter fun i => φ (a i) = φ (a k)) v = 0 := by
  induction S using Finset.strongInductionOn generalizing u with
  | _ S ih =>
    let p : I → Prop := fun i => φ (a i) = φ (a k)
    let b : I → Point d := fun i => a i - a k
    let v := op b c (s.filter p) u
    by_cases hz : v = 0
    · refine ⟨u,hu,hl,he,?_⟩
      funext x
      change op a c (s.filter p) u x = 0
      have hp := congrFun hz (x+a k)
      simpa [v,op,b, add_assoc, add_sub_cancel] using hp
    obtain ⟨y,hy⟩ : ∃ y, u y ≠ 0 := by by_contra! h; exact hu (funext h)
    obtain ⟨m,hmem,hmin⟩ := S.exists_min_image id ⟨φ y,hl y hy⟩
    have hv : Layers φ v (S.erase m) := by
      intro x hx
      obtain ⟨i,hi,hne⟩ := exists_ne_zero_of_sum_ne_zero hx
      have ht := hl (x+b i) (by intro he;exact hne (by rw [he,smul_zero]))
      have hp : φ (a i) = φ (a k) := (mem_filter.mp hi).2
      simp only [b,map_add,map_sub,hp,sub_self,add_zero] at ht
      refine mem_erase.mpr ⟨?_,ht⟩
      intro hxm
      have he' : op b c s u x = 0 := by
        have h := congrFun he (x-a k)
        simpa only [op,b,sub_add_eq_add_sub, add_sub_assoc, Pi.zero_apply] using h
      have hrest : op b c (s.filter fun i => ¬p i) u x = 0 := by
        refine sum_eq_zero fun j hj => ?_
        obtain ⟨hj,hpj⟩ := mem_filter.mp hj
        have hlt : φ (a j) < φ (a k) := lt_of_le_of_ne (hm j hj) hpj
        have hzero : u (x+b j) = 0 := by
          by_contra hu'
          have hlow : m ≤ φ (x+b j) := hmin _ (hl _ hu')
          rw [map_add,hxm] at hlow
          have hn : φ (b j) < 0 := by unfold b; rw [map_sub]; exact sub_neg.mpr hlt
          exact (add_lt_of_neg_right m hn).not_ge hlow
        rw [hzero,smul_zero]
      apply hx
      have hs := op_split b c s p u x
      rw [he',hrest,add_zero] at hs
      exact hs
    have hev : op a c s v = 0 := by
      unfold v
      rw [op_comm _ _ _ _ _ _ _,he,op_zero]
    obtain ⟨w,hw,hL,ho,ht⟩ := ih _ (erase_ssubset hmem) hv hz hev
    exact ⟨w,hw,fun x hx => (mem_erase.mp (hL x hx)).2,ho,ht⟩

/-- Every normalized column group represented in the relation contains
at least two shifts. No scalar interpolation or spectral assumptions. -/
theorem repeated_shift (S : Finset H) (hl : Layers φ u S) (hu : u ≠ 0)
    (he : op a c s u = 0) (hc : ∀ i ∈ s, c i ≠ 0) (i : I) (hi : i ∈ s) :
    ∃ j ∈ s, j ≠ i ∧ φ (a j) = φ (a i) := by
  induction s using Finset.strongInductionOn generalizing u with
  | _ s ih =>
    obtain ⟨k,hk,hm⟩ := s.exists_max_image (fun j => φ (a j)) ⟨i,hi⟩
    obtain ⟨v,hv,hL,ho,ht⟩ := peel_top hk hm S hl hu he
    let p := fun j => φ (a j) = φ (a k)
    by_cases hp : φ (a i) = φ (a k)
    · by_contra! hn
      apply hv
      funext x
      have h := congrFun ht (x - a i)
      unfold op at h
      rw [sum_eq_single i] at h
      · simp [hc i hi] at h
        exact h
      · intro j hj hji
        exact (hn j (mem_filter.mp hj).1 hji ((mem_filter.mp hj).2.trans hp.symm)).elim
      · simp [hi,hp]
    let t := s.filter fun j => ¬p j
    have hsub : t ⊂ s := filter_ssubset.mpr ⟨k,hk,not_not.mpr rfl⟩
    have he' : op a c t v = 0 := by
      funext x
      have h := op_split a c s p v x
      have hh : op a c (s.filter p) v = 0 := ht
      rw [ho,hh,Pi.zero_apply,zero_add] at h
      exact h
    obtain ⟨j,hj,h⟩ := ih t hsub hL hv he'
      (fun j hj => hc _ (mem_filter.mp hj).1) (mem_filter.mpr ⟨hi,hp⟩)
    exact ⟨j,(mem_filter.mp hj).1,h⟩

end CriticalLattice.Translation
