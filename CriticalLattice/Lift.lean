import CriticalLattice.Project

/-! Lifting a harmonic function to one extra coordinate. -/
noncomputable section
namespace CriticalLattice

open Finset
open scoped Classical
variable {d R : ℕ} {E : Type*}

/-- The extra coordinate comes first. -/
def put (t : ℤ) (x : Point d) : Point (d+1) := Fin.cons t x

def drop (y : Point (d+1)) : Point d := fun i => y i.succ

@[simp] lemma put_zero (t : ℤ) (x : Point d) : put t x 0 = t := by simp [put]
@[simp] lemma put_succ (t : ℤ) (x : Point d) (i : Fin d) : put t x i.succ = x i := by simp [put]
@[simp] lemma drop_put (t : ℤ) (x : Point d) : drop (put t x) = x := by funext i;simp [drop]
@[simp] lemma put_drop (y : Point (d+1)) : put (y 0) (drop y) = y := by
  funext i
  cases i using Fin.cases <;> simp [drop]

def up (u : Point d → E) (x : Point (d+1)) := u (drop x)
def down (v : Point (d+1) → E) (x : Point d) := v (put 0 x)

@[simp] lemma down_up (u : Point d → E) : down (up u) = u := by
  funext x;simp [down,up]

@[simp] lemma drop_add (x y : Point (d+1)) : drop (x+y) = drop x + drop y := rfl
@[simp] lemma drop_sub (x y : Point (d+1)) : drop (x-y) = drop x - drop y := rfl

@[simp] lemma drop_axis_zero : drop (axis 0 : Point (d+1)) = 0 := by
  funext i
  simp [drop,axis]

@[simp] lemma drop_axis_succ (i : Fin d) :
    drop (axis i.succ) = axis i := by
  funext j
  simp [drop,axis,Pi.single_apply]

@[simp] lemma put_axis_add (t : ℤ) (x : Point d) :
    put t x + axis 0 = put (t+1) x := by
  funext j
  cases j using Fin.cases <;> simp [axis]

lemma descends {v : Point (d+1) → E} (hv : translate (axis 0) v = v) :
    up (down v) = v := by
  have h (t : ℤ) (x : Point d) : v (put (t+1) x) = v (put t x) := by
    simpa [translate] using congrFun hv (put t x)
  have h' (t : ℤ) (x : Point d) : v (put 0 x) = v (put t x) := by
    induction t using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [h]; exact ih
    | pred n ih => exact ih.trans (by simpa using h (-↑n-1) x)
  funext y
  simpa only [up,down,put_drop] using h' (y 0) (drop y)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem harmonic_up_iff (u : Point d → E) : Harmonic (up u) ↔ Harmonic u := by
  have h (y : Point (d+1)) :
      (((2:ℝ)*(d+1 : ℕ)) • up u y =
        ∑ i : Fin (d+1), (up u (y+axis i) + up u (y-axis i))) ↔
      (((2:ℝ)*d) • u (drop y) = ∑ i : Fin d,
        (u (drop y+axis i) + u (drop y-axis i))) := by
    rw [Fin.sum_univ_succ,Nat.cast_succ,mul_add,mul_one,add_comm ((2:ℝ)*d),add_smul,two_smul]
    simp only [up,drop_add,drop_sub,drop_axis_succ,drop_axis_zero,add_zero,sub_zero,
      add_right_inj]
  constructor
  · intro hu x
    have h₁ := (h (put 0 x)).mp (hu _)
    simpa only [drop_put] using h₁
  exact fun hu y => (h y).mpr (hu _)


lemma box_put_iff (t : ℤ) (x : Point d) :
    put t x ∈ box (d+1) R ↔ t ∈ Icc (-(R:ℤ)) (R:ℤ) ∧ x ∈ box d R := by
  simp only [mem_box,mem_Icc]
  rw [Fin.forall_fin_succ]
  simp only [put_zero,put_succ]

lemma lift_count_card (p : Point d → Prop) (R : ℕ) :
    ((box (d+1) R).filter (fun y => p (drop y))).card =
      (2*R+1)*((box d R).filter p).card := by
  let f : ℤ × Point d → Point (d+1) := fun z => put z.1 z.2
  have hi : Function.Injective f := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    apply Prod.ext
    · exact congrFun h 0
    · simpa [f] using congrArg drop h
  have he : (box (d+1) R).filter (fun y => p (drop y)) =
      ((Icc (-(R:ℤ)) (R:ℤ)) ×ˢ (box d R).filter p).image f := by
    ext y
    constructor
    · intro hy
      obtain ⟨hb,hp⟩ := mem_filter.mp hy
      obtain ⟨ht,hx⟩ := (box_put_iff _ _).mp
        (show put (y 0) (drop y) ∈ box (d+1) R by simpa only [put_drop] using hb)
      exact mem_image.mpr ⟨(y 0,drop y),mem_product.mpr ⟨ht,mem_filter.mpr ⟨hx,hp⟩⟩,put_drop y⟩
    · intro hy
      obtain ⟨⟨t,x⟩,hz,rfl⟩ := mem_image.mp hy
      obtain ⟨ht,hx⟩ := mem_product.mp hz
      obtain ⟨hb,hp⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(box_put_iff _ _).mpr ⟨ht,hb⟩,by simpa [f] using hp⟩
  have hc : (Icc (-(R:ℤ)) (R:ℤ)).card = 2*R+1 := by rw [Int.card_Icc]; omega
  rw [he,card_image_of_injective _ hi,card_product,hc]

lemma odd_step (ho : Odd d) : K (d+1) = K d + 1 := by
  rw [Nat.odd_iff] at ho
  unfold K
  omega

theorem lift_count (ho : Odd d) {p : ℕ → Point d → Prop} (hp : CriticalCount p) :
    CriticalCount (fun R y => p R (drop y)) := by
  obtain ⟨C,N,hN⟩ := hp
  refine ⟨3*C,N+1,fun R hR => ?_⟩
  rw [lift_count_card, odd_step ho, pow_succ]
  have hm : 2*R+1 ≤ 3*R := by omega
  exact (Nat.mul_le_mul hm (hN R (by omega))).trans_eq (by ring)

omit [NormedSpace ℝ E] in
lemma ZeroType.down {w : Point (d+1) → E} (hw : ZeroType w) :
    ZeroType (CriticalLattice.down w) := by
  intro ε hε
  obtain ⟨N,hN⟩ := hw ε hε
  refine ⟨N,fun R hR x hx => hN _ hR _ ?_⟩
  exact (box_put_iff _ _).mpr ⟨by simp, hx⟩

end CriticalLattice
