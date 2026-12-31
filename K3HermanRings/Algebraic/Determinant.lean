module

public import K3HermanRings.Algebraic.Polynomial
import Mathlib.Tactic

/-! # Polynomiality of the augmented Jacobian -/

@[expose] public noncomputable section

namespace K3HermanRings.Algebraic

open Projective Geometry Cover Model Penteract Deck Intersection Set Filter Cech MvPolynomial Double
open scoped Topology

 

open PolynomialOn

def ambientBasis : Module.Basis Axes ℂ Four :=
  (Pi.basisFun ℂ Digit).prod (Pi.basisFun ℂ Digit)

theorem basis_left (i : Digit) : ambientBasis (Sum.inl i) = (basis i,0) := by
  simp [ambientBasis,Module.Basis.prod_apply,Model.basis]

theorem basis_right (i : Digit) : ambientBasis (Sum.inr i) = (0,basis i) := by
  simp [ambientBasis,Module.Basis.prod_apply,Model.basis]

theorem j_poly (F : Frame) (s : Param) (i : Digit) (j : Axes) :
    PolynomialOn (fun z => F.J s z (ambientBasis j) i) := by
  cases j with
  | inl j =>
    obtain rfl|rfl := (by decide : ∀ j : Digit, j=0 ∨ j=1) j
    · simp only [basis_left,Frame.first,dx]
      exact PolynomialOn.pencil s (two F.two) (fun l => const (F.one.m 0 l)) (one F.one 1) i
    · simp only [basis_left,Frame.second,dz]
      exact PolynomialOn.pencil s (two F.two) (one F.one 0) (fun l => const (F.one.m 1 l)) i
  | inr j =>
    obtain rfl|rfl := (by decide : ∀ j : Digit, j=0 ∨ j=1) j
    · simp only [basis_right,Frame.third,dx]
      exact PolynomialOn.pencil _ (one F.one) (fun l => const (F.two.m 0 l)) (two F.two 1) i
    · simp only [basis_right,Frame.fourth,dz]
      exact PolynomialOn.pencil _ (one F.one) (two F.two 0) (fun l => const (F.two.m 1 l)) i

theorem entry_poly (F : Frame) (s : Param) (L : Row) (i j : Axes) :
    PolynomialOn (fun z => ambientBasis.repr ((L.prod (F.J s z)) (ambientBasis j)) i) := by
  cases i with
  | inl i =>
    simp only [ambientBasis,Module.Basis.prod_repr_inl,Pi.basisFun_repr,ContinuousLinearMap.prod_apply]
    exact PolynomialOn.const _
  | inr i =>
    simp only [ambientBasis,Module.Basis.prod_repr_inr,Pi.basisFun_repr,ContinuousLinearMap.prod_apply]
    exact j_poly _ _ _ _

theorem det_polynomial (F : Frame) (s : Param) (L : Row) :
    PolynomialOn (fun z => (L.prod (F.J s z)).det) := by
  classical
  simp only [ContinuousLinearMap.det,← LinearMap.det_toMatrix ambientBasis,Matrix.det_apply',
    LinearMap.toMatrix_apply,ContinuousLinearMap.coe_coe]
  apply PolynomialOn.sum
  intro a
  exact (PolynomialOn.const _).mul (PolynomialOn.prod _ (fun i => entry_poly F s L (a i) i))

end K3HermanRings.Algebraic
end
