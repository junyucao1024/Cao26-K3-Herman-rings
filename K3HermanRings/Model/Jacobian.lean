module

public import K3HermanRings.Model.Entire
import Mathlib.Tactic

/-! # The diagonal and antidiagonal Jacobians at the central graphs -/

public noncomputable section

namespace K3HermanRings.Model

open scoped Real

private theorem dsine (d : CPhase) (i : Digit) :
    HasFDerivAt (fun x : CPhase => sn (x i))
      (cs (d i) • ((π : ℂ) • (ContinuousLinearMap.proj i : CPhase →L[ℂ] ℂ))) d :=
  (Complex.hasDerivAt_sin (π * d i)).comp_hasFDerivAt d
    ((hasFDerivAt_apply (𝕜 := ℂ) i d).const_mul (π : ℂ))

private theorem dshift (d b : CPhase) (i : Digit) :
    HasFDerivAt (fun x : CPhase => sn (x i - b i))
      (cs (d i - b i) • ((π : ℂ) • (ContinuousLinearMap.proj i : CPhase →L[ℂ] ℂ))) d :=
  (Complex.hasDerivAt_sin (π * (d i - b i))).comp_hasFDerivAt d
    (((hasFDerivAt_apply (𝕜 := ℂ) i d).sub_const (b i)).const_mul (π : ℂ))

theorem derivative_first (b d w : CPhase) :
    fderiv ℂ (products b) d w 0 =
      sn (d 0) * (cs (d 1 - b 1) * (π * w 1)) +
      sn (d 1 - b 1) * (cs (d 0) * (π * w 0)) := by
  have h : Differentiable ℂ (products b) :=
    diff_products (differentiable_const b) differentiable_id
  have hh := (hasFDerivAt_apply (𝕜 := ℂ) 0 (products b d)).comp d (h d).hasFDerivAt
  have he := hh.unique ((dsine d 0).fun_mul (dshift d b 1))
  exact congrArg (fun L : CPhase →L[ℂ] ℂ => L w) he

theorem derivative_second (b d w : CPhase) :
    fderiv ℂ (products b) d w 1 =
      sn (d 0 - b 0) * (cs (d 1) * (π * w 1)) +
      sn (d 1) * (cs (d 0 - b 0) * (π * w 0)) := by
  have h : Differentiable ℂ (products b) :=
    diff_products (differentiable_const b) differentiable_id
  have hh := (hasFDerivAt_apply (𝕜 := ℂ) 1 (products b d)).comp d (h d).hasFDerivAt
  have he := hh.unique ((dshift d b 0).fun_mul (dsine d 1))
  exact congrArg (fun L : CPhase →L[ℂ] ℂ => L w) he

theorem diagonal (b w : CPhase) :
    fderiv ℂ (products b) 0 w =
      ![-sn (b 1) * (π * w 0),-sn (b 0) * (π * w 1)] := by
  rw [funext_iff,Fin.forall_fin_two,derivative_first,derivative_second]
  simp

theorem antidiagonal (b w : CPhase) :
    fderiv ℂ (products b) b w =
      ![sn (b 0) * (π * w 1),sn (b 1) * (π * w 0)] := by
  rw [funext_iff,Fin.forall_fin_two,derivative_first,derivative_second]
  simp

theorem invertible_of_kernel {L : End2} (h : ∀ w, L w = 0 → w = 0) : L.IsInvertible := by
  have hi : Function.Injective L := by
    intro w z he
    exact sub_eq_zero.mp (h (w-z) (by rw [map_sub, he,sub_self]))
  have hb : Function.Bijective L.toLinearMap :=
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨(LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv,rfl⟩

theorem center_regular {a : Phase} (ha : a ∈ window) {d : CPhase}
    (hd : d = 0 ∨ d = cpx a) : (fderiv ℂ (products (cpx a)) d).IsInvertible := by
  have hn : ∀ i, sn (cpx a i) ≠ 0 := sn_ne ha
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  apply invertible_of_kernel
  intro w hw
  rcases hd with rfl|rfl
  · rw [diagonal] at hw
    simpa only [funext_iff,Fin.forall_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one,Pi.zero_apply,
      mul_eq_zero, neg_eq_zero, hn, hp, false_or] using hw
  · rw [antidiagonal] at hw
    simpa only [funext_iff,Fin.forall_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one,Pi.zero_apply,
      mul_eq_zero, hn, hp, false_or,and_comm] using hw

@[simp] theorem products_zero (b : CPhase) : products b 0 = 0 := by
  ext i
  fin_cases i <;> simp [products]

@[simp] theorem products_self (b : CPhase) : products b b = 0 := by
  ext i
  fin_cases i <;> simp [products]

end K3HermanRings.Model
end
