import CriticalLattice.PositiveLiouville

/-! Published reference statements and checks of their parameter conventions.
All inputs are propositions. No axiom or proof of these propositions is
postulated. The proof in the manuscript develops its own lattice variants. -/
noncomputable section
open Real Set MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal
namespace CriticalLattice.External

/-- Continuous Remez inequality. BLMS, arXiv:1712.07902v1, Lemma 3.1.
Upper bounds on the smaller set replace the supremum. -/
def Remez : Prop :=
  ∀ (P : Polynomial ℝ) (k : ℕ), P.natDegree ≤ k →
  ∀ a b : ℝ, ∀ E : Set ℝ, MeasurableSet E → E ⊆ Icc a b → 0 < volume.real E →
  ∀ M : ℝ, (∀ x ∈ E, |P.eval x| ≤ M) → ∀ y ∈ Icc a b,
    |P.eval y| ≤ (4*(b-a)/volume.real E)^k*M

abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℝ

def eval {d : ℕ} (P : Poly d) (x : Point d) : ℝ :=
  MvPolynomial.eval (fun i => (x i : ℝ)) P

def lap {d : ℕ} (u : Point d → ℝ) (x : Point d) :=
  Filtering.nbr u x - 2*d*u x

theorem lap_zero_iff {d : ℕ} (u : Point d → ℝ) : lap u = 0 ↔ Harmonic u := by
  rw [funext_iff]
  exact forall_congr' fun _ => sub_eq_zero.trans eq_comm

/-- Bou-Rabee, arXiv:2611.39828, Lemma 2.2. Integer N and box radius
floor(rho N). The bound on the total degree is inclusive. -/
def LargeScale (d : ℕ) : Prop :=
  ∃ (ρ : ℝ) (N₀ : ℕ), 0 < ρ ∧ ∀ N ≥ N₀, ∀ m r : ℕ, 1 ≤ m → (m:ℝ) ≤ ρ*N →
    1 ≤ r → r ≤ m+1 → ∀ u : Point d → ℝ, (∀ x ∈ box d (3*N), lap^[r] u x = 0) →
    ∀ M : ℝ, (∀ x ∈ box d (3*N), |u x| ≤ M) →
    ∃ P : Poly d, P.totalDegree ≤ m ∧
      ∀ x ∈ box d ⌊ρ*N⌋₊, |u x - eval P x| ≤ ((2:ℝ)^m)⁻¹ * M

/-- Bou-Rabee, Lemma 3.1. The target cube is real. The hypothesis
bounds each individual degree and the growth exponent is d*k. -/
def DiscreteRemez (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ R N : ℝ, 1 ≤ R → R ≤ N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ A : Finset (Point d), A ⊆ box d ⌊R⌋₊ → δ*(box d ⌊R⌋₊).card ≤ (A.card:ℝ) →
    ∀ k : ℕ, (k:ℝ) ≤ δ*R / 2^(d+1) → ∀ P : Poly d, (∀ i, P.degreeOf i ≤ k) →
    ∀ M : ℝ, (∀ x ∈ A, |eval P x| ≤ M) → ∀ x : Fin d → ℝ, (∀ i, |x i| ≤ 3*N) →
      |MvPolynomial.eval x P| ≤ (C*N/(δ*R))^(d*k) * M

/-- Graph form of the dual endpoint Stein-Tomas theorem.
The parameter dimension is n = d-2, and the ambient dimension is n+1. -/
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

def extension {n : ℕ} (φ : V n → ℝ) (F : V n → ℂ) (x : V n × ℝ) : ℂ :=
  ∫ w, Complex.exp (((⟪x.1,w⟫ + x.2*φ w : ℝ) : ℂ) * Complex.I) * F w

def SteinTomas (n : ℕ) : Prop :=
  ∀ U : Set (V n), IsOpen U → ∀ K : Set (V n), IsCompact K → K ⊆ U →
  ∀ φ : V n → ℝ, ContDiffOn ℝ ∞ φ U →
    (∀ w ∈ U, Function.Injective (fderiv ℝ (fderiv ℝ φ) w)) →
  ∃ C : ℝ, 0 < C ∧ ∀ F : V n → ℂ, MemLp F 2 volume →
    (∀ᵐ w ∂volume, w ∉ K → F w = 0) →
    eLpNorm (extension φ F) (ENNReal.ofReal (2*((n:ℝ)+2)/n)) volume ≤
      ENNReal.ofReal C * eLpNorm F 2 volume

theorem exponents (d : ℕ) (hd : 3 ≤ d) :
    2*((((d-2:ℕ):ℝ))+2)/(d-2:ℕ) = 2*(d:ℝ)/(d-2) ∧
    (2*(d:ℝ)/(d-2))/d = (2*(d:ℝ)/(d-2)-2)/2 ∧
    (2*(d:ℝ)/(d+2))⁻¹ + (2*(d:ℝ)/(d-2))⁻¹ = 1 := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0:ℝ) < d := by linarith
  have h₂ : 0 < (d:ℝ)-2 := by linarith
  rw [Nat.cast_sub (by omega : 2 ≤ d)]
  push_cast
  exact ⟨by ring,by field_simp; ring,by field_simp; ring⟩

end CriticalLattice.External
