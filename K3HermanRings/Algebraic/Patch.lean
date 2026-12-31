module

public import K3HermanRings.Algebraic.Affine
import Mathlib.Tactic

/-! # Principal patches for the inverse map -/

@[expose] public noncomputable section

namespace K3HermanRings.Algebraic

open Projective Geometry Cover Model Penteract Deck Intersection Set Filter Cech MvPolynomial Double
open scoped Topology

variable {s : Param} {p : Surface s} {e b : Indices}

open Cech.Affine

def pass (s : Param) (i d : Digit) : Set (Surface s) :=
  {p | (p.val.1 i).rep d ≠ 0}

def patch (s : Param) (e : Indices) (i : Digit) (j : Fin 3) :=
  U s e ∩ {p | quad (binary e p i) (infinityPt j) ≠ 0}

variable (h : Good s)

theorem patch_open (e : Indices) (i : Digit) (j : Fin 3) :
    (chart h e).Open (patch s e i j) :=
  (quad_reg (fun l => regY h e l (U s e)) i (infinityPt j)).nonzero (ZOpen.chart h e e)

include h in
theorem patch_cover (hp : p ∈ U s e) (i : Digit) : ∃ j, p ∈ patch s e i j := by
  obtain ⟨j,hj⟩ := (proper_binary h e p i).choose_infinity
  exact ⟨j,hp,hj⟩

theorem pass_open (e : Indices) (i d : Digit) : (chart h e).Open (pass s i d) := by
  intro p hp hq
  obtain ⟨j,hj⟩ := patch_cover h hp i
  have eq (q : Surface s) (hq' : q ∈ patch s e i j) :
      q ∈ pass s i d ↔ move e i j q d ≠ 0 := by
    obtain ⟨hu,he⟩ := move_eq h hq'.1 (i := i) (j := j) hq'.2
    exact digit_iff hu he
  have hr := (reg_move h e i j d _).nonzero (patch_open h e i j)
  obtain ⟨a,ha,hs⟩ := hr p hp ⟨hj,(eq _ hj).mp hq⟩
  exact ⟨a,ha,fun q hq' => (eq q (hs hq').1).mpr (hs hq').2⟩

theorem box_open (e d : Indices) : (chart h e).Open (box s e d) := by
  have he : box s e d = U s e ∩ (pass s 0 (d 0) ∩ pass s 1 (d 1)) := by
    ext p
    exact and_congr_right fun _ => Fin.forall_fin_two
  rw [he]
  exact (ZOpen.chart h e e).inter ((pass_open h _ _ _).inter (pass_open h _ _ _))

theorem axis_reg (e d : Indices) (i : Digit) :
    (chart h e).Reg (fun p => axis d p.val.1 i) (box s e d) := by
  apply Reg.local
  intro p hp _
  obtain ⟨j,hj⟩ := patch_cover h hp i
  refine ⟨_,patch_open h e i j,hj,?_⟩
  have eq (q : Surface s) (hq : q ∈ box s e d ∩ patch s e i j) :=
    move_eq h hq.1.1 (i := i) (j := j) hq.2.2
  refine ((reg_move h e i j (d i + 1) _).div (reg_move h e i j (d i) _)
    (fun q _ hq => (digit_iff (eq q hq).1 (eq q hq).2).mp (hq.1.2 i))).congr ?_
  exact fun q _ hq => (affine_eq (eq q hq).1 (eq q hq).2 _).symm

theorem coords_reg (e d : Indices) (i : Axes) :
    (chart h e).Reg (fun p => (piece s e d).coord p i) (box s e d) := by
  cases i with
  | inl j => exact axis_reg h _ _ j
  | inr j => exact regY h _ j _

end K3HermanRings.Algebraic
end
