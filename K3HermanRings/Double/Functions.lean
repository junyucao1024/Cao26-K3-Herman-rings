module

public import K3HermanRings.Double.Inverse
import Mathlib.Tactic

/-! # Regularity of the two binary resultants on each affine square -/

@[expose] public noncomputable section

namespace K3HermanRings.Double

open Projective Geometry Cover Model Penteract Deck Intersection Set Filter Cech MvPolynomial
open scoped Topology

variable {s : Param} {p : Surface s} {e b : Indices}

open Cech.Affine

variable {σ : Type} {C : Affine (Surface s) σ} {V : Set (Surface s)}
  (hy : ∀ i, C.Reg (fun p => Y e p i) V)

include hy in
theorem section_reg (x z : Vec) (a : Digit) :
    C.Reg (fun p => Cover.pencil s (fixed e (Y e p)) x z a) V := by
  have hf (j i : Digit) : C.Reg (fun p => fixed e (Y e p) i j) V := by
    simp only [fixed_eq]
    split
    · exact Reg.const _ _ _
    · exact hy _
  simp only [Cover.pencil,eqns_formula,Matrix.cons_val_zero,Matrix.cons_val_one]
  apply Reg.sum
  intro k _
  exact (Reg.const _ _ _).mul (((((Reg.const _ _ _).mul (hf _ _)).mul
    (Reg.const _ _ _)).mul (hf _ _)).mul (Reg.const _ _ _))

include hy in
theorem bin_reg (i : Digit) (x z : Vec) (a : Digit) :
    C.Reg (fun p => binary e p i x z a) V := by
  unfold binary oriented
  by_cases he : i = 0
  · simp only [ite_eq_left he]
    exact section_reg hy _ _ _
  simp only [ite_eq_right he]
  exact section_reg hy _ _ _

include hy in
theorem wedge_reg (i : Digit) (x z u v : Vec) :
    C.Reg (fun p => det (binary e p i x z) (binary e p i u v)) V :=
  ((bin_reg hy _ _ _ 0).mul (bin_reg hy _ _ _ 1)).sub
    ((bin_reg hy _ _ _ 1).mul (bin_reg hy _ _ _ 0))

include hy in
theorem quad_reg (i : Digit) (x : Vec) : C.Reg (fun p => quad (binary e p i) x) V :=
  wedge_reg hy _ _ _ _ _

include hy in
theorem polar_reg (i : Digit) (x u : Vec) :
    C.Reg (fun p => polar (binary e p i) x u) V :=
  (wedge_reg hy _ _ _ _ _).add (wedge_reg hy _ _ _ _ _)

theorem reg_move (h : Good s) (e : Indices) (i : Digit) (j : Fin 3) (d : Digit)
    (V : Set (Surface s)) : (chart h e).Reg (fun p => move e i j p d) V := by
  have hy (i : Digit) := regY h e i V
  simp only [move,recover,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact (((Reg.const _ _ _).mul (quad_reg hy _ _)).mul (Reg.const _ _ _)).add
    (((((Reg.const _ _ _).mul (regW h e _)).mul (Reg.const _ _ _)).sub
      (polar_reg hy _ _ _)).mul (Reg.const _ _ _))

end K3HermanRings.Double
end
