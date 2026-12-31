module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Five binary factors

The first four slots are ordered x, y, z, w. The last slot selects an
equation. All tests on real input coefficients take place over ℂ.
-/

@[expose] public noncomputable section

namespace K3HermanRings

abbrev Slot := Fin 5
abbrev Digit := Fin 2
abbrev Word := Slot → Digit
abbrev PairVec (K : Type) := Digit → K
abbrev Five (K : Type) := Slot → PairVec K
abbrev Tensor5 (K : Type) := Word → K
abbrev Param := Tensor5 ℝ

namespace Penteract

variable {K : Type} [CommRing K]

/-- The form given by the 32 entries of the tensor. -/
def contract (s : Tensor5 K) (x : Five K) : K :=
  ∑ w : Word, s w * ∏ i : Slot, x i (w i)

/-- Homogeneous representatives in every slot. -/
def Proper (x : Five K) : Prop := ∀ i, x i ≠ 0

/-- A vanishing first jet in the five projective factors. -/
def Critical (s : Tensor5 K) : Prop :=
  ∃ x : Five K, Proper x ∧ ∀ i : Slot, ∀ a : PairVec K, contract s (Function.update x i a) = 0

/-- A rank singularity of a three-factor determinantal model. -/
def RankZero (s : Tensor5 K) : Prop :=
  ∃ i j : Slot, i ≠ j ∧ ∃ x : Five K, Proper x ∧ ∀ a b : PairVec K,
    contract s (Function.update (Function.update x i a) j b) = 0

def baseChange (s : Param) : Tensor5 ℂ := fun w => s w

/-- Avoid simultaneous first-jet and rank degeneracies, including those
in the auxiliary models that involve the equation slot. -/
def Good (s : Param) : Prop := ¬ Critical (baseChange s) ∧ ¬ RankZero (baseChange s)

end Penteract
end K3HermanRings
end
