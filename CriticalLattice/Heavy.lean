import CriticalLattice.FiniteCover
import CriticalLattice.Counts

/-! The quantitative conclusion of a heavy-plane estimate. -/

noncomputable section
namespace CriticalLattice
open Finset
open scoped Classical

variable {d : ℕ}

lemma incidence_sum (ps : Finset (Plane d)) (sites : Finset (Point d)) :
    ∑ P ∈ ps, (sites.filter P.Holds).card ≤ sites.card * Fintype.card (Signature d) := by
  have hswap : ∑ P ∈ ps, (sites.filter P.Holds).card =
      ∑ x ∈ sites, (ps.filter (fun P => P.Holds x)).card := by
    simp only [card_filter]
    rw [sum_comm]
  rw [hswap]
  simpa using sum_le_sum (s:=sites) (fun x _ => Plane.incidences ps x)

/-- A family of planes each containing at least R^K/A of a common set of at
most B R^K points has bounded cardinality, with an explicit constant. -/
theorem heavy_count (ps : Finset (Plane d)) (sites : Finset (Point d))
    (R A B : ℕ) (hr : 0 < R) (hs : sites.card ≤ B * R^K d)
    (hh : ∀ P ∈ ps, R^K d ≤ A * (sites.filter P.Holds).card) :
    ps.card ≤ A * B * Fintype.card (Signature d) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < R^K d by positivity)
  calc
    ps.card * R^K d = ∑ _P ∈ ps, R^K d := by simp
    _ ≤ ∑ P ∈ ps, A * (sites.filter P.Holds).card := sum_le_sum hh
    _ = A * ∑ P ∈ ps, (sites.filter P.Holds).card := (mul_sum _ _ _).symm
    _ ≤ A * (sites.card * Fintype.card (Signature d)) :=
      Nat.mul_le_mul_left _ (incidence_sum ps sites)
    _ ≤ A * ((B * R^K d) * Fintype.card (Signature d)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs)
    _ = _ := by ring

def Plane.offset (P : Plane d) (z : Point (d-K d)) : Plane d :=
  { P with level := P.level + z }

/-- Distances are measured in the signed equations, i.e. integer offsets. -/
def Close (B : ℕ) (P : Plane d) (x : Point d) : Prop :=
  ∃ z ∈ box (d-K d) B, (P.offset z).Holds x

lemma cover_offset (ps : Finset (Plane d)) (B : ℕ) (s : Set (Point d))
    (h : ∀ x ∈ s, ∃ P ∈ ps, Close B P x) :
    Coverable s (ps.card * (2*B+1)^(d-K d)) := by
  refine ⟨(ps ×ˢ box (d-K d) B).image fun a => a.1.offset a.2,?_,fun x hx => ?_⟩
  · exact card_image_le.trans (by rw [card_product,card_box])
  obtain ⟨P,hP,z,hz,he⟩ := h x hx
  exact ⟨_,mem_image.mpr ⟨(P,z),mem_product.mpr ⟨hP,hz⟩,rfl⟩,he⟩

/-- A local conclusion, independently at each fixed site. The plane is
allowed to depend both on the site and on the radius. -/
def HeavyAt (sites : ℕ → Finset (Point d)) (A B : ℕ) (x : Point d) : Prop :=
  ∃ N, ∀ R ≥ N, ∃ P : Plane d, Close B P x ∧
    R^K d ≤ A * ((sites R).filter P.Holds).card

theorem global_of_heavy (support : Set (Point d)) (sites : ℕ → Finset (Point d))
    (A B C N : ℕ) (hc : ∀ R ≥ N, (sites R).card ≤ C * R^K d)
    (hh : ∀ x ∈ support, HeavyAt sites A B x) :
    Coverable support (A*C*Fintype.card (Signature d) * (2*B+1)^(d-K d)) := by
  apply finite_to_global
  intro s hs
  have hx : ∀ x : ↥s, HeavyAt sites A B x := fun x => hh x.val (hs x.property)
  unfold HeavyAt at hx
  choose n hn using hx
  let R := (∑ x, n x) + N + 1
  have hR (x : ↥s) : n x ≤ R :=
    (single_le_sum (f:=n) (fun _ _ => Nat.zero_le _) (mem_univ x)).trans
      (by unfold R;omega)
  choose P hclose hheavy using fun x => hn x R (hR x)
  let ps := univ.image P
  have hcard : ps.card ≤ A*C*Fintype.card (Signature d) := by
    apply heavy_count ps (sites R) R A C (by unfold R;omega) (hc R (by unfold R;omega))
    intro Q hQ
    obtain ⟨x,_,rfl⟩ := mem_image.mp hQ
    exact hheavy x
  have hcover : ∀ x ∈ (↑s : Set _), ∃ Q ∈ ps, Close B Q x :=
    fun x hx => ⟨P ⟨x,hx⟩,mem_image.mpr ⟨⟨x,hx⟩,mem_univ _,rfl⟩,hclose ⟨x,hx⟩⟩
  obtain ⟨qs,hq,hcov⟩ := cover_offset ps B _ hcover
  exact ⟨qs,hq.trans (Nat.mul_le_mul_right _ hcard),hcov⟩

variable {E : Type*} [NormedAddCommGroup E]

def largeSites (v : Point d → E) (η : ℝ) (R : ℕ) :=
  (box d R).filter fun x => Real.exp (η*R) < ‖v x‖

theorem supported_of_heavy {v : Point d → E} (hc : SmallExponentialNorm v)
    {η : ℝ} (hη : 0 < η) (A B : ℕ)
    (hh : ∀ x, v x ≠ 0 → HeavyAt (largeSites v η) A B x) :
    PlaneSupported v := by
  obtain ⟨C,N,hN⟩ := hc η hη
  have h : ∀ R ≥ N, (largeSites v η R).card ≤ C*R^K d := by
    intro R hR
    convert hN R hR using 1
    congr 1
  obtain ⟨ps,_,hp⟩ := global_of_heavy {x | v x ≠ 0} (largeSites v η) A B C N h hh
  exact ⟨ps,hp⟩

end CriticalLattice
