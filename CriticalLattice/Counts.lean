import CriticalLattice.Rigidity

/-! The converse directions and necessary constant constraints of Theorem 1.1. -/
noncomputable section
namespace CriticalLattice
open Finset
open scoped Classical

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]

def CriticalCount (p : ℕ → Point d → Prop) : Prop :=
  ∃ C R₀ : ℕ, ∀ R ≥ R₀, ((box d R).filter (p R)).card ≤ C * R^K d

def SmallLowerSet (u : Point d → ℝ) (b : ℝ) : Prop :=
  CriticalCount (fun _ x => u x < b)

def SmallUpperNorm (u : Point d → E) (B : ℝ) : Prop :=
  CriticalCount (fun _ x => B < ‖u x‖)

def SmallExponentialNorm (u : Point d → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → CriticalCount (fun R x => Real.exp (ε*R) < ‖u x‖)

def SmallExponentialLower (u : Point d → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → CriticalCount (fun R x => u x < -Real.exp (ε*R))

lemma count_supported (hd : 3 ≤ d) (ps : Finset (Plane d)) (R : ℕ)
    (p : Point d → Prop) [DecidablePred p] (h : ∀ x ∈ box d R, p x → Covered ps x) :
    ((box d R).filter p).card ≤ ps.card * (2*R+1)^K d := by
  refine le_trans (card_le_card ?_) (covered_count hd ps 0 R)
  intro x hx
  obtain ⟨hb,hp⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hb,by simpa only [zero_add] using h x hb hp⟩

lemma critical_of_supported (hd : 3 ≤ d) {v : Point d → E}
    (hv : PlaneSupported v) (p : ℕ → Point d → Prop) (N : ℕ)
    (hp : ∀ R ≥ N, ∀ x ∈ box d R, p R x → v x ≠ 0) : CriticalCount p := by
  obtain ⟨ps,hps⟩ := hv
  refine ⟨ps.card * 3^K d, N+1, fun R hR => ?_⟩
  rw [mul_assoc, ← mul_pow]
  exact (count_supported hd ps R _ (fun x hx h => hps x (hp R (by omega) x hx h))).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

theorem count_meets_complement (hd : 3 ≤ d) {p : ℕ → Point d → Prop}
    (hc : CriticalCount p) {v : Point d → E} (hv : PlaneSupported v) :
    ∀ N : ℕ, ∃ R ≥ N, ∃ x ∈ box d R, v x = 0 ∧ ¬ p R x := by
  intro N
  obtain ⟨C,R₀,hc⟩ := hc
  obtain ⟨ps,hps⟩ := hv
  let R := N + C + R₀ + ps.card + 1
  refine ⟨R,by unfold R;omega,?_⟩
  by_contra! h
  let nz : Point d → Prop := fun x => v x ≠ 0
  have hsub : box d R ⊆ ((box d R).filter nz) ∪
      ((box d R).filter (p R)) := by
    intro x hx
    by_cases he : v x = 0
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,h x hx he⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hx,he⟩)
  have hg := (card_le_card hsub).trans (card_union_le _ _)
  have hp := count_supported hd ps R nz (fun x _ => hps x)
  have hq : ((box d R).filter (p R)).card ≤ C * (2*R+1)^K d :=
    (hc R (by unfold R;omega)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hi := hg.trans (Nat.add_le_add hp hq)
  rw [card_box, ← add_mul] at hi
  have hlt : (ps.card+C)*(2*R+1)^K d < (2*R+1)^(K d+1) := by
    rw [pow_succ, Nat.mul_comm (ps.card+C)]
    exact Nat.mul_lt_mul_of_pos_left (by unfold R;omega) (by positivity)
  exact (hlt.trans_le (Nat.pow_le_pow_right (by omega) (K_lt hd))).not_ge hi

theorem lower_one_sided_iff (hd : 3 ≤ d) {v : Point d → ℝ} (hv : PlaneSupported v)
    (c b : ℝ) : SmallLowerSet (fun x => c + v x) b ↔ b ≤ c := by
  constructor
  · intro h
    obtain ⟨_,_,x,_,hx,hx'⟩ := count_meets_complement hd h hv 0
    simpa [hx] using hx'
  · intro h
    exact critical_of_supported hd hv _ 0 fun _ _ x _ hx hzero =>
      h.not_gt (by simpa [hzero] using hx)

theorem upper_norm_iff (hd : 3 ≤ d) {v : Point d → E} (hv : PlaneSupported v)
    (c : E) (B : ℝ) : SmallUpperNorm (fun x => c + v x) B ↔ ‖c‖ ≤ B := by
  constructor
  · intro h
    obtain ⟨_,_,x,_,hx,hx'⟩ := count_meets_complement hd h hv 0
    simpa [hx] using hx'
  · intro h
    exact critical_of_supported hd hv _ 0 fun _ _ x _ hx hzero =>
      h.not_gt (by simpa [hzero] using hx)

theorem moving_threshold (hd : 3 ≤ d) {v w : Point d → E} (hv : PlaneSupported v)
    (hw : ZeroType w) : SmallExponentialNorm (w+v) := by
  intro ε hε
  obtain ⟨N,hN⟩ := hw ε hε
  apply critical_of_supported hd hv _ N
  intro R hR x hx hp he
  exact (hN R hR x hx).not_gt (by simpa [he] using hp)

theorem moving_lower_threshold (hd : 3 ≤ d) {v w : Point d → ℝ}
    (hv : PlaneSupported v) (hw : ZeroType w) : SmallExponentialLower (w+v) := by
  intro ε hε
  obtain ⟨N,hN⟩ := hw ε hε
  apply critical_of_supported hd hv _ N
  intro R hR x hx hp he
  have h := hN R hR x hx
  rw [Real.norm_eq_abs, abs_le] at h
  exact h.1.not_gt (by simpa [he] using hp)

end CriticalLattice
