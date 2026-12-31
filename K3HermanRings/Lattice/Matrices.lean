module

public import K3HermanRings.Numerals
public import K3HermanRings.Lattice.Gram
import Mathlib.Tactic

/-!
# The two pullback matrices, acting on coefficient columns

Row and column order is x, y, z, w. The order of multiplication is
reversed from the composition on points.
-/

@[expose] public noncomputable section

open scoped K3HermanRings.Numerals

namespace K3HermanRings.Lattice

open Intersection Pencil Penteract Deck Projective
open scoped Matrix Real

def MA : Matrix Ax Ax ℝ := !![-1,0,0,0; 2,1,2,0; 0,0,-1,0; 2,0,2,1]
def MB : Matrix Ax Ax ℝ := !![1,2,0,2; 0,-1,0,0; 0,2,1,2; 0,0,0,-1]
def MT : Matrix Ax Ax ℝ := !![-1,-2,0,-2; 2,7,2,8; 0,-2,-1,-2; 2,8,2,7]

theorem multiply : MA * MB = MT := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [MA,MB,MT,Matrix.mul_apply,Fin.sum_univ_four]

theorem preserve : MTᵀ * gram * MT = gram := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [MT,gram,Matrix.mul_apply,Fin.sum_univ_four]

variable {s : Param} (h : Good s) (P Q : Pencil s)

theorem eval_A (i : Digit) :
    mass h ((left s i).pre (A_regular h)) Q =
      -mass h (left s i) Q + 2 * mass h (right s 0) Q + 2 * mass h (right s 1) Q := by
  linarith [action_A h Q i]

theorem eval_B (i : Digit) :
    mass h ((right s i).pre (B_regular h)) Q =
      -mass h (right s i) Q + 2 * mass h (left s 0) Q + 2 * mass h (left s 1) Q := by
  linarith [action_B h Q i]

theorem move_A : mass h P (Q.pre (A_regular h)) = mass h (P.pre (A_regular h)) Q := by
  rw [← mass_A h P (Q.pre (A_regular h))]
  have he : (Q.pre (A_regular h)).pre (A_regular h) = Q := by
    cases Q
    simp [Pencil.pre,Function.comp_def]
  rw [he]

theorem move_B : mass h P (Q.pre (B_regular h)) = mass h (P.pre (B_regular h)) Q := by
  rw [← mass_B h P (Q.pre (B_regular h))]
  have he : (Q.pre (B_regular h)).pre (B_regular h) = Q := by
    cases Q
    simp [Pencil.pre,Function.comp_def]
  rw [he]

theorem matrix_A (j : Ax) :
    mass h ((H s j).pre (A_regular h)) Q = ∑ i, MA i j * mass h (H s i) Q := by
  have hr (i) : mass h ((right s i).pre (A_regular h)) Q = mass h (right s i) Q := rfl
  fin_cases j <;> simp [MA,Fin.sum_univ_four,H,hr,eval_A]
  ring

theorem matrix_B (j : Ax) :
    mass h ((H s j).pre (B_regular h)) Q = ∑ i, MB i j * mass h (H s i) Q := by
  have hr (i) : mass h ((left s i).pre (B_regular h)) Q = mass h (left s i) Q := rfl
  fin_cases j <;> simp [MB,Fin.sum_univ_four,H,hr,eval_B] <;> ring

theorem matrix_T (j : Ax) :
    mass h ((H s j).pre (T_regular h)) Q = ∑ i, MT i j * mass h (H s i) Q := by
  change mass h (((H s j).pre (B_regular h)).pre (A_regular h)) Q = _
  rw [← move_A,matrix_B,← multiply]
  simp_rw [move_A,matrix_A,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

def pull (h : Good s) : (Pencil s → ℝ) →ₗ[ℝ] (Pencil s → ℝ) where
  toFun f Q := f ((Q.pre (A_regular h)).pre (B_regular h))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_numeric :
    pull h (numerical h P) = numerical h (P.pre (T_regular h)) := by
  funext Q
  unfold pull
  change mass h P ((Q.pre _).pre _) / _ = _
  rw [move_B,move_A]
  rfl

theorem columns (j : Ax) :
    pull h (classes h j) = ∑ i, MT i j • classes h i := by
  unfold classes
  rw [pull_numeric]
  funext Q
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,numerical,matrix_T,Finset.sum_div,
    mul_div_assoc]

theorem invariant_span : ∀ a ∈ span h, pull h a ∈ span h := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [columns]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self j))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

end K3HermanRings.Lattice
end
