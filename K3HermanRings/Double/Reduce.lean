module

public import K3HermanRings.Double.Equation
import Mathlib.Tactic

/-! # Quadratic reduction over the whole affine plane -/

@[expose] public noncomputable section

namespace K3HermanRings.Double

open Projective Geometry Cover Model Penteract Deck Intersection Set Filter Cech MvPolynomial
open scoped Topology

variable {s : Param} {p : Surface s} {e b : Indices}

abbrev PlanePoly := Poly Digit

def reducedBranch (s : Param) (e : Indices) := branch s e (X : Digit → PlanePoly)

theorem reduced_eval (hp : p ∈ U s e) :
    aeval (Y e p) (reducedBranch s e) = W e p ^ 2 := by
  rw [relation hp,reducedBranch,branch_eval]
  simp only [Function.comp_def,aeval_X]

theorem quadratic (s : Param) (e : Indices) (r : R) :
    ∃ a b : PlanePoly, ∀ p ∈ U s e, aeval (xyz e p) r =
      aeval (Y e p) a + aeval (Y e p) b * W e p := by
  induction r using MvPolynomial.induction_on with
  | C c => exact ⟨C c,0,fun p _ => by simp⟩
  | add r t hr ht =>
    obtain ⟨a,b,he⟩ := hr
    obtain ⟨c,d,hf⟩ := ht
    refine ⟨a+c,b+d,fun p hp => ?_⟩
    rw [map_add,he p hp,hf p hp,map_add,map_add]
    ring
  | mul_X r i hr =>
    obtain ⟨a,b,he⟩ := hr
    cases i with
    | none =>
      refine ⟨b * reducedBranch s e,a,fun p hp => ?_⟩
      rw [map_mul,he p hp,aeval_X,xyz,map_mul,reduced_eval hp]
      ring
    | some i =>
      refine ⟨a * X i,b * X i,fun p hp => ?_⟩
      rw [map_mul,he p hp,aeval_X,xyz,map_mul,map_mul,aeval_X]
      ring

end K3HermanRings.Double
end
