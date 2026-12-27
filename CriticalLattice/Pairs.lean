import CriticalLattice.Lift

/-! Sharpness example in all dimensions. The construction prepends cancelling
pairs and starts with a growing exponential on one or two free axes. -/
noncomputable section
namespace CriticalLattice.Example
open Finset
open scoped Classical
variable {d R : ℕ} {u : Point d → ℝ} {α : ℝ}

def Eigen (u : Point d → ℝ) (α : ℝ) : Prop :=
  ∀ x, α * u x = ∑ i : Fin d, (u (x+axis i)+u (x-axis i))

def active (u : Point d → ℝ) (R : ℕ) := (box d R).filter fun x => u x ≠ 0

@[simp] lemma mem_active {x : Point d} : x ∈ active u R ↔ x ∈ box d R ∧ u x ≠ 0 := by
  exact mem_filter

def double (u : Point d → ℝ) (z : Point (d+2)) :=
  if z 0 + drop z 0 = 0 then ((-1:ℝ) ^ (z 0)) * u (drop (drop z)) else 0

lemma parity_plus (t : ℤ) : (-1:ℝ)^(t+1) = -((-1:ℝ)^t) := by
  rw [zpow_add₀ (by norm_num)]
  simp

lemma parity_minus (t : ℤ) : (-1:ℝ)^(t-1) = -((-1:ℝ)^t) := by
  rw [zpow_sub₀ (by norm_num)]
  simp [div_eq_mul_inv]

lemma paired_cancel (u : Point d → ℝ) (z : Point (d+2)) :
    (double u (z+axis 0) + double u (z-axis 0)) +
    (double u (z+axis (Fin.succ 0)) + double u (z-axis (Fin.succ 0))) = 0 := by
  have ha : (axis (0 : Fin (d+2))) 0 = 1 := by simp [axis]
  have hb : (axis (0 : Fin (d+1))) 0 = 1 := by simp [axis]
  have hc : (axis (Fin.succ (0 : Fin (d+1)))) 0 = 0 := by simp [axis]
  simp only [double,drop_add,drop_sub,drop_axis_zero,drop_axis_succ,add_zero,sub_zero,
    Pi.add_apply,Pi.sub_apply,Pi.zero_apply,ha,hb,hc,parity_plus,parity_minus]
  rw [show z 0 + 1 + drop z 0 = z 0 + (drop z 0 + 1) by ring,
      show z 0 - 1 + drop z 0 = z 0 + (drop z 0 - 1) by ring]
  split_ifs <;> ring

lemma remaining (u : Point d → ℝ) (z : Point (d+2)) (j : Fin d) :
    double u (z + axis j.succ.succ) + double u (z - axis j.succ.succ) =
    (if z 0 + drop z 0 = 0 then (-1:ℝ) ^ (z 0) else 0) *
      (u (drop (drop z)+axis j) + u (drop (drop z)-axis j)) := by
  have ha (n) (i : Fin n) : axis i.succ 0 = 0 := by simp [axis]
  simp only [double,drop_add,drop_sub,drop_axis_succ,Pi.add_apply,Pi.sub_apply,ha,add_zero,sub_zero]
  split <;> ring

lemma lift_pair (hu : Eigen u α) : Eigen (double u) α := by
  intro z
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,← add_assoc,paired_cancel,zero_add]
  simp_rw [remaining]
  rw [← mul_sum,← hu]
  unfold double
  split <;> ring

lemma double_put (u : Point d → ℝ) (t : ℤ) (x : Point d) :
    double u (put t (put (-t) x)) = (-1:ℝ)^t * u x := by simp [double]

lemma double_count (u : Point d → ℝ) (R : ℕ) :
    (active (double u) R).card = (2*R+1)*(active u R).card := by
  let f : ℤ × Point d → Point (d+2) := fun p => put p.1 (put (-p.1) p.2)
  have hf : Function.Injective f := by
    rintro ⟨t,x⟩ ⟨s,y⟩ h
    apply Prod.ext
    · exact congrFun h 0
    · simpa [f] using congrArg (fun z => drop (drop z)) h
  have he : active (double u) R =
      ((Icc (-(R:ℤ)) (R:ℤ)) ×ˢ active u R).image f := by
    ext z
    constructor
    · intro hz
      obtain ⟨hb,hv⟩ := mem_active.mp hz
      have h : z 0 + drop z 0 = 0 := by by_contra h;exact hv (by simp [double,h])
      have h' : -(z 0) = drop z 0 := by omega
      have he : f (z 0,drop (drop z)) = z := by simp [f,h']
      have hb' : f (z 0,drop (drop z)) ∈ box (d+2) R := he.symm ▸ hb
      simp only [f,box_put_iff] at hb'
      have h₀ : u (drop (drop z)) ≠ 0 := by
        intro h₀
        exact hv (by simp [double,h₀])
      exact mem_image.mpr ⟨_, mem_product.mpr ⟨hb'.1,mem_active.mpr ⟨hb'.2.2,h₀⟩⟩, he⟩
    intro hz
    obtain ⟨⟨t,x⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨ht,hx⟩ := mem_product.mp h
    obtain ⟨hb,hv⟩ := mem_active.mp hx
    have ht' : -t ∈ Icc (-(R:ℤ)) (R:ℤ) := by
      change t ∈ _ at ht
      rw [mem_Icc] at ht ⊢
      omega
    apply mem_active.mpr
    refine ⟨(box_put_iff _ _).mpr ⟨ht,(box_put_iff _ _).mpr ⟨ht',hb⟩⟩,?_⟩
    simp only [f,double_put]
    exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) hv
  have hc : (Icc (-(R:ℤ)) (R:ℤ)).card = 2*R+1 := by rw [Int.card_Icc];omega
  rw [he,card_image_of_injective _ hf, card_product,hc]

end CriticalLattice.Example
