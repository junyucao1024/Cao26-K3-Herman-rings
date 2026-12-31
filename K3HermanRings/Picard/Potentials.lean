module

public import K3HermanRings.Lattice.Matrices
public import K3HermanRings.Algebraic.Comparison
import Mathlib.Tactic

/-! # Real first Chern classes modulo global potentials -/

@[expose] public noncomputable section

namespace K3HermanRings.Picard

open Projective Geometry Cover Model Penteract Deck Intersection Pencil Set Filter Calculus MeasureTheory
  K3HermanRings.Lattice Residue Volume
open scoped Topology Real ContDiff

variable {s : Param} {p : Surface s}

/-- Test a (1,1)-form in all charts on all tangent vectors. -/
structure Probe (s : Param) where
  U : Set CPhase
  j : CPhase → Surface s
  x : CPhase
  v : CPhase
  hj : Chart U j
  hx : x ∈ U

abbrev Data (s : Param) := Probe s → ℝ

def exactForms (s : Param) : Submodule ℝ (Data s) where
  carrier := {a | ∃ F : Surface s → ℝ, Smooth F ∧ ∀ z, a z = lap (F ∘ z.j) z.x z.v}
  zero_mem' := ⟨fun _ => 0,Smooth.const _,fun z => (lap_const 0 _ _).symm⟩
  add_mem' := by
    rintro a b ⟨F,hF,he⟩ ⟨G,hG,hh⟩
    refine ⟨F+G,hF.add hG,fun z => ?_⟩
    rw [Pi.add_apply,he,hh]
    exact (lap_add (hF z.hj z.hx) (hG z.hj z.hx) z.v).symm
  smul_mem' := by
    rintro c a ⟨F,hF,he⟩
    refine ⟨c • F,fun _ _ hj _ hx => (hF hj hx).const_smul c,fun z => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul,he]
    exact (lap_smul _ _ _ _).symm

abbrev Class (s : Param) := Data s ⧸ exactForms s

def cl (s : Param) := (exactForms s).mkQ

def fsForm (P : Pencil s) : Data s := fun z => P.normSq z.j z.x z.v

def c₁ (P : Pencil s) := cl s (fsForm P)

variable {f : Surface s ≃ₜ Surface s}

def pullData (hf : RegularMap f) (hi : RegularMap f.symm) : Data s →ₗ[ℝ] Data s where
  toFun a z := a ⟨z.U,f ∘ z.j,z.x,z.v,z.hj.post f hf hi,z.hx⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pullClass (hf : RegularMap f) (hi : RegularMap f.symm) : Class s →ₗ[ℝ] Class s :=
  (exactForms s).mapQ (exactForms s) (pullData hf hi) (by
    rintro a ⟨F,hF,he⟩
    exact ⟨F ∘ f,hF.pre hf hi,fun z => he ⟨_,_,z.x,z.v,z.hj.post f hf hi,z.hx⟩⟩)

theorem pull_c₁ (hf : RegularMap f) (hi : RegularMap f.symm) (P : Pencil s) :
    pullClass hf hi (c₁ P) = c₁ (P.pre hf) := rfl

theorem cl_exact {a : Data s} (ha : a ∈ exactForms s) : cl s a = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ha

theorem cl_eq {a b : Data s} (hab : a - b ∈ exactForms s) : cl s a = cl s b :=
  (Submodule.Quotient.eq _).mpr hab

end K3HermanRings.Picard
end
