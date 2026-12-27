import CriticalLattice.Geometry

/-! Compactness of exact plane covers. A point is incident to finitely many
of the permitted translates. Finite subcovers of uniformly bounded size for
finite samples therefore give a global cover with the same bound. -/

noncomputable section
namespace CriticalLattice
open Finset
open scoped Classical
variable {d : ℕ}

abbrev Signature (d : ℕ) := (Fin (d-K d) → Finset (Fin d)) × (Fin d → Bool)

namespace Plane

def signature (P : Plane d) : Signature d :=
  (P.block, fun j => decide (P.sign j = 1))

/-- An unordered plane may have several presentations. Counting presentations
only enlarges the bound by a dimension-dependent factor. -/
theorem determined_at {x : Point d} {P Q : Plane d} (hp : P.Holds x) (hq : Q.Holds x)
    (he : P.signature = Q.signature) : P = Q := by
  have hblock : P.block = Q.block := congrArg Prod.fst he
  have hs : P.sign = Q.sign := by
    funext j
    have hh : decide (P.sign j = 1) = decide (Q.sign j = 1) :=
      congrFun (congrArg Prod.snd he) j
    rcases P.unit j with hp|hp <;> rcases Q.unit j with hq|hq <;> norm_num [hp,hq] at hh <;> exact hp.trans hq.symm
  have hl : P.level = Q.level := by
    funext i
    specialize hp i
    rw [hs,hblock] at hp
    exact hp.symm.trans (hq i)
  cases P
  cases Q
  simp only at hblock hs hl
  subst_vars
  rfl

theorem finite_through (x : Point d) : {P : Plane d | P.Holds x}.Finite := by
  refine Set.Finite.of_injOn (f:=signature) ?_ ?_ (Set.finite_univ)
  · exact Set.mapsTo_univ _ _
  · intro P hP Q hQ he
    exact determined_at hP hQ he

theorem incidences (ps : Finset (Plane d)) (x : Point d) :
    (ps.filter (fun P => P.Holds x)).card ≤ Fintype.card (Signature d) := by
  rw [← card_univ]
  apply card_le_card_of_injOn signature
  · exact fun _ _ => mem_univ _
  intro P hp Q hq he
  exact determined_at (mem_filter.mp hp).2 (mem_filter.mp hq).2 he

end Plane

def Coverable (A : Set (Point d)) (N : ℕ) : Prop :=
  ∃ ps : Finset (Plane d), ps.card ≤ N ∧ ∀ x ∈ A, Covered ps x

theorem finite_to_global (A : Set (Point d)) (N : ℕ)
    (h : ∀ s : Finset (Point d), (↑s : Set _) ⊆ A → Coverable (↑s : Set (Point d)) N) :
    Coverable A N := by
  induction N generalizing A with
  | zero =>
    refine ⟨∅,by simp,fun x hx => ?_⟩
    obtain ⟨ps,hps,hc⟩ := h {x} (by simpa)
    have he : ps = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hps)
    simpa [he] using hc x (by simp)
  | succ N ih =>
    by_cases hz : A = ∅
    · exact ⟨∅,by simp,by simp [hz]⟩
    obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr hz
    let t := (Plane.finite_through x).toFinset
    have step : ∃ P ∈ t, Coverable {y ∈ A | ¬P.Holds y} N := by
      by_contra! hbad
      have witness : ∀ P : ↥t, ∃ s : Finset (Point d),
          (↑s : Set _) ⊆ {y ∈ A | ¬P.val.Holds y} ∧ ¬ Coverable (↑s : Set (Point d)) N := by
        intro P
        by_contra! hn
        exact hbad P.val P.property (ih _ hn)
      choose s hs using witness
      let big := insert x (t.attach.biUnion s)
      have hb : (↑big : Set _) ⊆ A := by
        intro y hy
        rcases mem_insert.mp hy with rfl|hy
        · exact hx
        obtain ⟨P,_,hp⟩ := mem_biUnion.mp hy
        exact ((hs P).1 hp).1
      obtain ⟨ps,hps,hc⟩ := h big hb
      obtain ⟨P,hP,hPx⟩ := hc x (mem_insert_self _ _)
      let Q : ↥t := ⟨P,by simpa [t] using hPx⟩
      apply (hs Q).2
      refine ⟨ps.erase P,?_,fun y hy => ?_⟩
      · rw [card_erase_of_mem hP];omega
      have hy' : y ∈ big :=
        mem_insert_of_mem (mem_biUnion.mpr ⟨Q,mem_attach _ _,hy⟩)
      obtain ⟨P',hP',hP'y⟩ := hc y hy'
      have hn : P' ≠ P := by rintro rfl; exact ((hs Q).1 hy).2 hP'y
      exact ⟨P',mem_erase.mpr ⟨hn,hP'⟩,hP'y⟩
    obtain ⟨P,_,ps,hps,hc⟩ := step
    refine ⟨insert P ps,(card_insert_le _ _).trans (by omega),fun y hy => ?_⟩
    by_cases hp : P.Holds y
    · exact ⟨P,mem_insert_self _ _,hp⟩
    obtain ⟨Q,hq,hQy⟩ := hc y ⟨hy,hp⟩
    exact ⟨Q,mem_insert_of_mem hq,hQy⟩

end CriticalLattice
