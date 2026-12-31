module

public import K3HermanRings.Picard.Rank
import Mathlib.Tactic

/-! # The induced action on the four-dimensional algebraic subspace -/

@[expose] public noncomputable section

namespace K3HermanRings.Picard

open Projective Geometry Cover Model Penteract Deck Intersection Pencil Set Filter Calculus MeasureTheory
  K3HermanRings.Lattice Residue Volume
open scoped Topology Real ContDiff

variable {s : Param} {p : Surface s}

variable (h : Good s)

theorem relation (P Q R S : Pencil s) {f : Surface s → ℝ} (hf : Smooth f)
    (he : ∀ z : Probe s, lap (f ∘ z.j) z.x z.v =
      fsForm P z + fsForm Q z - (2 * fsForm R z + 2 * fsForm S z)) :
    c₁ Q = -c₁ P + (2 : ℝ) • c₁ R + (2 : ℝ) • c₁ S := by
  have hh := cl_eq (a := fsForm P + fsForm Q)
    (b := (2 : ℝ) • fsForm R + (2 : ℝ) • fsForm S)
    (show _ ∈ exactForms s from ⟨f,hf,fun z => (he z).symm⟩)
  rw [map_add,map_add,map_smul,map_smul] at hh
  rw [c₁,c₁,c₁,c₁,add_assoc,← hh,neg_add_cancel_left]

theorem left_A (i : Digit) :
    c₁ ((left s i).pre (A_regular h)) = -c₁ (left s i) +
      (2:ℝ) • c₁ (right s 0) + (2:ℝ) • c₁ (right s 1) :=
  relation _ _ _ _ (smooth_A h i) fun z => (relation_A h i (z.hj.analytic _ z.hx)).2 _

theorem right_B (i : Digit) :
    c₁ ((right s i).pre (B_regular h)) = -c₁ (right s i) +
      (2:ℝ) • c₁ (left s 0) + (2:ℝ) • c₁ (left s 1) :=
  relation _ _ _ _ (smooth_B h i) fun z => relation_B h i (z.hj.analytic _ z.hx) _

def actA := pullClass (f := A h) (A_regular h) (by rw [symm_A]; exact A_regular h)

def actB := pullClass (f := B h) (B_regular h) (by rw [symm_B]; exact B_regular h)

def act := pullClass (f := T h) (T_regular h) (T_inv_regular h)

theorem column_A (j : Ax) : actA h (generator s j) = ∑ i, MA i j • generator s i := by
  have hr (i) : c₁ ((right s i).pre (A_regular h)) = c₁ (right s i) := rfl
  rw [actA,generator,pull_c₁]
  fin_cases j <;> simp [MA,generator,H,Fin.sum_univ_four,hr,left_A]
  abel

theorem column_B (j : Ax) : actB h (generator s j) = ∑ i, MB i j • generator s i := by
  have hr (i) : c₁ ((left s i).pre (B_regular h)) = c₁ (left s i) := rfl
  rw [actB,generator,pull_c₁]
  fin_cases j <;> simp [MB,generator,H,Fin.sum_univ_four,hr,right_B] <;> abel

theorem column (j : Ax) : act h (generator s j) = ∑ i, MT i j • generator s i := by
  change actA h (actB h (generator s j)) = _
  rw [column_B,map_sum,← multiply]
  simp_rw [map_smul,column_A,Finset.smul_sum,Matrix.mul_apply,Finset.sum_smul,smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]

theorem invariant : ∀ a ∈ ambient s, act h a ∈ ambient s := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [column]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self j))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

end K3HermanRings.Picard
end
