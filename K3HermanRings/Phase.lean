module

public import K3HermanRings.Numerals
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Rotation coordinates

We use turns on the covering vector space. The frequency in radians is
`radians a`. No preferred lift of a point of the real torus is needed.
-/

@[expose] public noncomputable section

open scoped K3HermanRings.Numerals

namespace K3HermanRings

abbrev Phase := Fin 2 → ℝ
abbrev CPhase := Fin 2 → ℂ
abbrev Mode := Fin 2 → ℤ
abbrev TwoTorus := Fin 2 → AddCircle (1 : ℝ)

def cpx (x : Phase) : CPhase := fun i => x i

def real (z : CPhase) : Phase := fun i => (z i).re

def tor (x : Phase) : TwoTorus := fun i => x i

def radians (a : Phase) : Phase := fun i => 2 * Real.pi * a i

def pairing (k : Mode) (a : Phase) : ℝ := ∑ i, (k i : ℝ) * a i

/-- The integer character evaluated in turns. -/
def dotMod (k : Mode) (x : TwoTorus) : AddCircle (1 : ℝ) := ∑ i, k i • x i

/-- The paper's exponent-three condition, using the quotient metric. -/
def torusDC (γ : ℝ) (x : TwoTorus) : Prop :=
  ∀ k : Mode, k ≠ 0 → γ / ‖k‖ ^ 3 ≤ ‖dotMod k x‖

def DC (γ : ℝ) (a : Phase) : Prop := torusDC γ (tor a)

/-- The same condition in radians, written without a quotient. -/
def AngleDC (γ : ℝ) (α : Phase) : Prop :=
  ∀ k : Mode, k ≠ 0 → ∀ j : ℤ,
    γ / ‖k‖ ^ 3 ≤ |pairing k α - (j : ℝ) * (2 * Real.pi)|

end K3HermanRings
end
