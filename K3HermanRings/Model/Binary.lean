module

public import K3HermanRings.Penteract.Chart
public import K3HermanRings.Phase.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Homogeneous binary equations and the equation slot -/

@[expose] public noncomputable section

namespace K3HermanRings.Model

open Penteract

variable {K : Type} [CommRing K]

def basis (i : Digit) : PairVec K := Pi.single i 1

@[simp] theorem basis_apply (i j : Digit) : (basis i : PairVec K) j = if j = i then 1 else 0 := by
  simp [basis, Pi.single_apply]

def form (s : Tensor5 K) (x y z w e : PairVec K) := contract s ![x,y,z,w,e]

def equations (s : Tensor5 K) (x y z w : PairVec K) : PairVec K :=
  fun j => form s x y z w (basis j)

def Meets (s : Tensor5 K) (x y z w : PairVec K) : Prop := equations s x y z w = 0

theorem contract_expand (s : Tensor5 K) (x : Five K) :
    contract s x = ∑ w, s w *
      (x 0 (w 0) * x 1 (w 1) * x 2 (w 2) * x 3 (w 3) * x 4 (w 4)) := by
  simp only [contract,Fin.prod_univ_five]

theorem form_eq (s : Tensor5 K) (x y z w e : PairVec K) :
    form s x y z w e = ∑ k : Word,
      s k * (x (k 0) * y (k 1) * z (k 2) * w (k 3) * e (k 4)) := by
  simp [form,contract_expand]

theorem form_coordinates (s : Tensor5 K) (x y z w e : PairVec K) :
    form s x y z w e =
      equations s x y z w 0 * e 0 + equations s x y z w 1 * e 1 := by
  simp only [equations,form_eq, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  generalize k 4 = i
  fin_cases i <;> simp <;> ring

theorem meets_iff (s : Tensor5 K) (x y z w : PairVec K) :
    Meets s x y z w ↔ ∀ e, form s x y z w e = 0 := by
  refine ⟨fun h e => ?_,fun h => funext fun j => h (basis j)⟩
  rw [form_coordinates,show equations s x y z w = 0 from h]
  simp

theorem equations_scale (s : Tensor5 K) (x y z w : PairVec K) (a b c d : K) :
    equations s (a • x) (b • y) (c • z) (d • w) =
      (a*b*c*d) • equations s x y z w := by
  funext i
  simp only [equations,form_eq,Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem equations_pencil (s v : Param) (l : ℝ) (x y z w : PairVec ℂ) :
    equations (baseChange (s + l • v)) x y z w =
      equations (baseChange s) x y z w + (l : ℂ) • equations (baseChange v) x y z w := by
  funext i
  simp only [equations,form_eq,Pi.add_apply,Pi.smul_apply, smul_eq_mul,baseChange,Complex.ofReal_add,
    Complex.ofReal_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem tensor_sum (f : Word → K) :
    ∑ w, f w = ∑ a : Digit, ∑ b : Digit, ∑ c : Digit, ∑ d : Digit, ∑ e : Digit,
      f ![a,b,c,d,e] := by
  let E : (Digit × Digit × Digit × Digit × Digit) ≃ Word :=
    { toFun := fun q => ![q.1,q.2.1,q.2.2.1,q.2.2.2.1,q.2.2.2.2]
      invFun := fun w => (w 0,w 1,w 2,w 3,w 4)
      left_inv := fun _ => rfl
      right_inv := fun w => by funext i; fin_cases i <;> rfl }
  rw [← E.sum_comp f]
  simp only [Fintype.sum_prod_type]
  rfl

end K3HermanRings.Model
end
