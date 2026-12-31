module

public import K3HermanRings.Model.Phase
public import K3HermanRings.Strip.Families
import Mathlib.Tactic

/-! # Evaluation of the smoothing in angular coordinates -/

@[expose] public noncomputable section

namespace K3HermanRings.Model

open Penteract
open scoped ContDiff

def angles (v : Param) (x y : CPhase) : CPhase :=
  equations (baseChange v) (cayley (x 0)) (cayley (y 0)) (cayley (x 1)) (cayley (y 1))

theorem angles_shift (v : Param) (x y : CPhase) (k : Mode) :
    angles v (x + turn k) (y + turn k) = angles v x y := by
  simp only [angles,turn,Pi.add_apply,cayley_shift, equations_scale,← sq,
    cs_int_sq,one_mul,one_smul]

theorem angles_star (v : Param) (x y : CPhase) :
    angles v (star x) (star y) = star (angles v x y) := by
  funext i
  simp only [angles,Pi.star_apply,cayley_star,equations,form_eq,baseChange,star_sum,
    star_mul,basis_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  split <;> simp
  ring

theorem angles_pencil (v : Param) (l : ℝ) (b : Phase) (x y : CPhase) :
    angles (smooth v (l,b)) x y =
      angles (center b) x y + (l : ℂ) • angles v x y :=
  equations_pencil _ _ _ _ _ _ _

def weight (b y : CPhase) : CPhase := ![cs (b 1) * y 0, cs (b 0) * y 1]

theorem weight_eq_zero {b : Phase} (hb : b ∈ window) (y : CPhase) :
    weight (cpx b) y = 0 ↔ y = 0 := by
  simp only [weight,cpx,funext_iff,Fin.forall_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Pi.zero_apply,mul_eq_zero,cs_ne hb, false_or]

def products (b d : CPhase) : CPhase :=
  ![sn (d 0) * sn (d 1 - b 1), sn (d 0 - b 0) * sn (d 1)]

theorem center_factors {b : Phase} (hb : b ∈ window) (x y : CPhase) :
    weight (cpx b) (angles (center b) x y) = products (cpx b) (x-y) := by
  simp only [weight, angles,center,equations_central,products,Pi.sub_apply,cpx,tune,
    funext_iff,Fin.forall_fin_two,Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rw [mul_left_comm, scaled_bilinear (cs_ne hb 1),cayley_bilinear,zero_mul,sub_zero]
  · rw [← mul_assoc,scaled_bilinear (cs_ne hb 0),cayley_bilinear,zero_mul,sub_zero]

/-- Entire equations in all variables, also at a zero of the smoothing parameter. -/
def deformed (v : Param) (l : ℂ) (b x y : CPhase) : CPhase :=
  products b (x - y) + l • weight b (angles v x y)

theorem deformed_eq {b : Phase} (hb : b ∈ window) (v : Param) (l : ℝ) (x y : CPhase) :
    deformed v l (cpx b) x y = weight (cpx b) (angles (smooth v (l,b)) x y) := by
  rw [deformed,← center_factors hb,angles_pencil]
  funext i
  fin_cases i <;> simp [weight] <;> ring

theorem deformed_iff {b : Phase} (hb : b ∈ window) (v : Param) (l : ℝ) (x y : CPhase) :
    deformed v l (cpx b) x y = 0 ↔ angles (smooth v (l,b)) x y = 0 := by
  rw [deformed_eq hb,weight_eq_zero hb]

theorem angles_formula (v : Param) (x y : CPhase) (i : Digit) :
    angles v x y i = ∑ k : Word,
      (v k : ℂ) * (cayley (x 0) (k 0) * cayley (y 0) (k 1) *
        cayley (x 1) (k 2) * cayley (y 1) (k 3) * basis i (k 4)) :=
  form_eq _ _ _ _ _ _

end K3HermanRings.Model
end
