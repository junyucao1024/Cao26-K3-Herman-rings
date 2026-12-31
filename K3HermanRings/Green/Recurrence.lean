module

public import K3HermanRings.Lattice.Degree
public import K3HermanRings.Picard.Action
import Mathlib.Tactic

/-! # A global potential for the degree recurrence -/

@[expose] public noncomputable section

namespace K3HermanRings.Green

open Projective Geometry Model Penteract Deck Intersection Pencil Set Filter Calculus MeasureTheory
  K3HermanRings.Lattice Residue Volume Picard
open scoped Topology Real ContDiff

variable {s : Param}

variable (h : Good s)

def total (s : Param) := ∑ j, generator s j

theorem annihilate : act h (act h (total s)) + total s = (14:ℝ) • act h (total s) := by
  simp only [total,map_add,Picard.column,map_smul,Fin.sum_univ_four]
  norm_num [MT]
  module

def omega (h : Good s) (n : ℤ) : Data s :=
  ∑ i, fsForm (shift h n (H s i))

theorem omega_zero : cl s (omega h 0) = total s := by
  simp only [omega,shift_zero,map_sum]
  rfl

theorem translate (n : ℤ) : cl s (omega h (n+1)) = act h (cl s (omega h n)) := by
  rw [omega,omega,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [shift_add,shift_one]
  rfl

theorem exists_defect :
    ∃ D : Surface s → ℝ, Smooth D ∧ ∀ z : Probe s,
    omega h 2 z + omega h 0 z - 14 * omega h 1 z = lap (D ∘ z.j) z.x z.v := by
  have he : cl s (omega h 2 + omega h 0 - (14:ℝ) • omega h 1) = 0 := by
    have ht := translate h 0
    rw [zero_add,omega_zero] at ht
    rw [map_sub,map_smul,map_add,omega_zero,show (2:ℤ) = 1+1 by decide,
      translate,ht,annihilate,sub_self]
  exact (Submodule.Quotient.mk_eq_zero (exactForms s)).mp he

def D (h : Good s) := (exists_defect h).choose

theorem smooth_D : Smooth (D h) := (exists_defect h).choose_spec.1

def push (n : ℤ) (z : Probe s) : Probe s :=
  ⟨_,_,z.x,z.v,((Rotation.deck h).power n).push z.hj,z.hx⟩

theorem shifted (n m : ℤ) (z : Probe s) :
    omega h n (push h m z) = omega h (n+m) z := by
  simp only [omega,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [shift_add]
  rfl

theorem recurrence (n : ℤ) (z : Probe s) :
    omega h (n+1) z + omega h (n-1) z - 14 * omega h n z =
      lap ((D h ∘ (T h ^ (n-1))) ∘ z.j) z.x z.v := by
  have he := (exists_defect h).choose_spec.2 (push h (n-1) z)
  rw [shifted,shifted,shifted,zero_add,show 2 + (n-1) = n+1 by omega,
    show 1+(n-1)=n by omega] at he
  exact he

def step (h : Good s) (n : ℤ) := D h ∘ (T h ^ (n-1))

theorem smooth_step (n : ℤ) : Smooth (step h n) :=
  (smooth_D h).pre (A := T h ^ (n-1)) ((Rotation.deck h).power _).regular
    ((Rotation.deck h).power _).back.regular

theorem bound_step : ∃ C : ℝ, 0 ≤ C ∧ ∀ n p, |step h n p| ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn ((smooth_D h).cont h).continuousOn
  exact ⟨max 0 C,le_max_left _ _,fun n p =>
    (hC ((T h ^ (n-1)) p) trivial).trans (le_max_right _ _)⟩

end K3HermanRings.Green
end
