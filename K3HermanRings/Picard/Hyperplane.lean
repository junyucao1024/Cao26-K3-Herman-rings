module

public import K3HermanRings.Picard.Class
import Mathlib.Tactic

/-! # The pullback of O(1) along a coordinate projection -/

@[expose] public noncomputable section

namespace K3HermanRings.Picard

open Projective Geometry Cover Model Penteract Deck Intersection Pencil Set Filter Calculus MeasureTheory
  K3HermanRings.Lattice Residue Volume
open scoped Topology Real ContDiff

variable {s : Param} {p : Surface s}

open Algebraic Cech.Affine

variable (P : Pencil s)

def patch (P : Pencil s) (i : Digit) := {p | (P p).rep i ≠ 0}

def tr (P : Pencil s) (i j : Digit) (x : Surface s) := (P x).rep j / (P x).rep i

def Coordinate (P : Pencil s) := ∀ e d, ∃ k : Digit,
  box s e d ⊆ patch P k ∧ (piece s e d).Reg (fun p => affine k (P p)) (box s e d)

theorem hyperplane (s : Param) (a : Ax) : Coordinate (H s a) := by
  intro e d
  have hx (i : Digit) : (piece s e d).Reg
      (fun p => affine (d i) (p.val.1 i)) (box s e d) :=
    (Reg.poly _ (MvPolynomial.X (Sum.inl i)) _).congr (fun _ _ _ => MvPolynomial.aeval_X _ _)
  have hy (i : Digit) : (piece s e d).Reg
      (fun p => affine (e i) (p.val.2 i)) (box s e d) :=
    (Reg.poly _ (MvPolynomial.X (Sum.inr i)) _).congr (fun _ _ _ => MvPolynomial.aeval_X _ _)
  fin_cases a
  · exact ⟨d 0,fun _ h => h.2 0,hx 0⟩
  · exact ⟨e 0,fun _ h => h.1 0,hy 0⟩
  · exact ⟨d 1,fun _ h => h.2 1,hx 1⟩
  · exact ⟨e 1,fun _ h => h.1 1,hy 1⟩

variable {P}

theorem Coordinate.reg (hc : Coordinate P) (e d : Indices) :
    ∃ k, box s e d ⊆ patch P k ∧ ∀ i, (piece s e d).Reg (tr P k i) (box s e d) := by
  obtain ⟨k,hk,ha⟩ := hc e d
  refine ⟨k,hk,fun i => ?_⟩
  by_cases he : k = i
  · subst i
    exact (Reg.const _ 1 _).congr (fun x hx _ => (div_self (hk hx)).symm)
  rw [← (by decide : ∀ k i : Digit, k ≠ i → k+1=i) _ _ he]
  exact ha

theorem Coordinate.op (hc : Coordinate P) (i : Digit) : IsZariskiOpen (patch P i) := by
  intro e d
  obtain ⟨k,hk,ha⟩ := hc.reg e d
  have he : patch P i ∩ (piece s e d).carrier = box s e d ∩ {p | tr P k i p ≠ 0} := by
    ext p
    rw [inter_comm,mem_inter_iff,mem_inter_iff]
    exact and_congr_right fun hp => by simp [patch,tr,show (P p).rep k ≠ 0 from hk hp]
  apply Cech.Affine.Open.rel
  rw [he]
  exact (ha i).nonzero (by simpa using! Cech.Affine.Open.principal (piece s e d) 1)

theorem Coordinate.transition (hc : Coordinate P) (i j : Digit) :
    IsRegular (tr P i j) (patch P i ∩ patch P j) := by
  intro e d
  obtain ⟨k,hk,ha⟩ := hc.reg e d
  apply Reg.rel
  refine (((ha j).mono inter_subset_right).div ((ha i).mono inter_subset_right) ?_).congr ?_
  · exact fun x _ hx => div_ne_zero hx.1.1 (hk hx.2)
  intro x _ hx
  exact div_div_div_cancel_right₀ (hk hx.2) _ _

def bundle (hc : Coordinate P) : Line s Digit where
  U := patch P
  op := hc.op
  cover x := good_digit (P x)
  g := tr P
  regular := hc.transition
  unit _ _ _ hi hj := div_ne_zero hj hi
  cocycle i j k x hi hj _ := by
    change (P x).rep i ≠ 0 at hi
    change (P x).rep j ≠ 0 at hj
    unfold tr
    field_simp

def fsMetric (hc : Coordinate P) : (bundle hc).Hermitian where
  φ i p := fs (affine i (P p))
  cd i z hi := P.phi_cd (z.hj.analytic _ z.hx) hi
  change i j p hi hj := by
    change (P p).rep i ≠ 0 at hi
    change (P p).rep j ≠ 0 at hj
    have he := size_affine (P p).rep_ne_zero (point_rep _) hi
    have ht := size_affine (P p).rep_ne_zero (point_rep _) hj
    change _ = Real.log (‖tr P i j p‖ ^ 2)
    rw [tr,norm_div,div_pow,Real.log_div (pow_ne_zero _ (norm_ne_zero_iff.mpr hj))
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hi))]
    linear_combination ht - he

theorem class_bundle (h : Good s) (hc : Coordinate P) :
    Line.classOf h (bundle hc) = c₁ P := by
  rw [Line.compute h (fsMetric hc)]
  rfl

end K3HermanRings.Picard
end
