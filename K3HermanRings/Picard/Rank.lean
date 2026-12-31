module

public import K3HermanRings.Picard.Pairing
public import K3HermanRings.Picard.Hyperplane
import Mathlib.Tactic

/-! # Four independent first Chern classes -/

@[expose] public noncomputable section

namespace K3HermanRings.Picard

open Projective Geometry Cover Model Penteract Deck Intersection Pencil Set Filter Calculus MeasureTheory
  K3HermanRings.Lattice Residue Volume
open scoped Topology Real ContDiff

variable {s : Param} {p : Surface s}

variable (h : Good s)

theorem algebraic (i : Ax) : generator s i ∈ néronSeveri h :=
  Submodule.subset_span ⟨Digit,bundle (hyperplane s i),class_bundle h (hyperplane s i)⟩

def pencilClass (i : Ax) : néronSeveri h := ⟨generator s i,algebraic h i⟩

theorem independent_classes : LinearIndependent ℝ (pencilClass h) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  apply Fintype.linearIndependent_iff.mp (independent h) a
  have he := congrArg (néronSeveri h).subtype ha
  rw [map_sum,map_zero] at he
  simp only [map_smul] at he
  exact he

theorem independent_integral : LinearIndependent ℤ (pencilClass h) :=
  (independent_classes h).restrict_scalars' (R := ℤ)

theorem rank : 4 ≤ ρ h := by
  simpa [Ax,ρ] using (independent_classes h).cardinal_le_rank

def ambient (s : Param) := Submodule.span ℝ (range (generator s))

theorem subspace : ambient s ≤ néronSeveri h :=
  Submodule.span_le.mpr (range_subset_iff.mpr (algebraic h))

include h in
theorem four : Module.finrank ℝ (ambient s) = 4 :=
  (finrank_span_eq_card (independent h)).trans (Fintype.card_fin 4)

end K3HermanRings.Picard
end
