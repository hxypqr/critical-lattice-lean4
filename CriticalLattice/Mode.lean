import CriticalLattice.Ray

/-! A single free-axis mode at first order. -/
noncomputable section
namespace CriticalLattice.Amplification

open Finset
open scoped Classical
variable {d r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An integer parameterization of a full-rank sublattice of a signed
K-plane. The free vector and the r transverse translations all lie in the
linear direction of P. -/
structure Frame (d r : ℕ) where
  P : Plane d
  a : Point d
  L : Point r →+ Point d
  full : r+1 = K d
  independent : Function.Injective (grid a L)
  tangent : ∀ q, P.normals (realPoint (grid a L q)) = 0

variable (F : Frame d r)

def Mode (u : Point d → E) : Prop :=
  (∀ x, ((2:ℝ)*d) • u x = u (x+F.a) + u (x-F.a)) ∧
  (∀ x i, ‖u (x+F.L (axis i))‖ = ‖u x‖)

variable {F} {u : Point d → E}

lemma Mode.transverse (h : Mode F u) (x : Point d) (z : Point r) :
    ‖u (x+F.L z)‖ = ‖u x‖ := by
  obtain ⟨n,w⟩ := Walk.exists_walk z
  induction w with
  | nil => simp
  | step w i ih => rw [map_add,← add_assoc,h.2,ih]
  | @back _ z w i ih =>
    rw [map_sub, ← add_sub_assoc]
    have hh := h.2 (x+F.L z-F.L (axis i)) i
    rw [sub_add_cancel] at hh
    exact hh.symm.trans ih
  | wait w ih => exact ih

lemma Mode.free (h : Mode F u) (x : Point d) :
    Recurrence d (fun t => u (x+t • F.a)) := by
  intro t
  dsimp only
  rw [h.1, add_smul, sub_smul, one_smul, ← add_assoc, ← add_sub_assoc]

def Frame.atPoint (F : Frame d r) (x : Point d) : Plane d :=
  { F.P with level := fun i => ∑ j ∈ F.P.block i, F.P.sign j * x j }

lemma Frame.Holds_self (F : Frame d r) (x : Point d) : (F.atPoint x).Holds x :=
  fun _ => rfl

lemma Frame.Holds_grid (F : Frame d r) (x : Point d) (q : ℤ × Point r) :
    (F.atPoint x).Holds (x + grid F.a F.L q) := by
  have h := ((F.atPoint x).holds_iff x).mp (F.Holds_self x)
  rw [Plane.holds_iff,realPoint_add,map_add]
  have hs : (F.atPoint x).normals = F.P.normals := rfl
  rw [hs,F.tangent,add_zero]
  exact h

def embed (F : Frame d r) (x : Point d) (σ : ℤ) (n : ℕ) (p : ℤ × Point r) :=
  x + grid F.a F.L (σ*(2*n+p.1),p.2)

lemma embed_inj (F : Frame d r) (x : Point d) {σ : ℤ} (hσ : σ ≠ 0) (n : ℕ) :
    Function.Injective (embed F x σ n) := by
  intro p q hp
  have he := F.independent (add_left_cancel hp)
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  exact Prod.ext (add_left_cancel (mul_left_cancel₀ hσ h₁)) h₂

theorem Mode.local_boost (hd : 3 ≤ d) (h : Mode F u) (x : Point d) (n : ℕ) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      ∀ p ∈ Icc (-(n:ℤ)) (n:ℤ) ×ˢ box r n, (2:ℝ)^n * ‖u x‖ ≤ ‖u (embed F x σ n p)‖ := by
  obtain ⟨σ,hσ,hgain⟩ := choose_ray hd (h.free x)
  refine ⟨σ,hσ,fun p hp => ?_⟩
  obtain ⟨ht,ht'⟩ := mem_Icc.mp (mem_product.mp hp).1
  let k := (2*(n:ℤ)+p.1).toNat
  have hk : n ≤ k := by unfold k; omega
  have hk' : (k:ℤ) = 2*(n:ℤ) + p.1 := by unfold k; omega
  have h₁ := hgain k
  rw [hk', zero_smul,add_zero] at h₁
  rw [embed,grid, ← add_assoc,h.transverse]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
    (norm_nonneg (u x))).trans h₁

end CriticalLattice.Amplification
