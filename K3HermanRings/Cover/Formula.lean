module

public import K3HermanRings.Cover.Projection
public import K3HermanRings.Projective.Regular
import Mathlib.Tactic

/-! # Principal-open formulas for the deck involution -/

@[expose] public noncomputable section

namespace K3HermanRings.Cover

open Model Projective Penteract

def axes (j : Digit → Digit) : VPair := fun i => basis (j i)

theorem choose_axis {x : Vec} (hx : x ≠ 0) : ∃ d, det x (basis d) ≠ 0 := by
  rcases binary_ne hx with h|h
  · exact ⟨1,by simp [det,h]⟩
  · exact ⟨0,by simp [det,h]⟩

theorem choose_axes {x : VPair} (hx : Valid x) : ∃ j, Transverse x (axes j) := by
  choose j hj using fun i => choose_axis (hx i)
  exact ⟨j,hj⟩

def pivot (j : Digit → Digit) (x : Lift) :=
  det (x.1 0) (axes j 0) * det (x.1 1) (axes j 1)

theorem pivot_ne {j : Digit → Digit} {x : Lift} :
    pivot j x ≠ 0 ↔ Transverse x.1 (axes j) := by
  simp [Transverse,pivot,Fin.forall_fin_two,not_or]

theorem pivot_poly (j : Digit → Digit) : Poly (pivot j) :=
  ((show PolyVec (fun x => x.1 0) from Poly.fst 0).det (PolyVec.basis _)).mul
    ((show PolyVec (fun x => x.1 1) from Poly.fst 1).det (PolyVec.basis _))

def formula (s : Param) (j : Digit → Digit) (x : Lift) : Lift :=
  (residual (pencil s x.2) x.1 (axes j),x.2)

theorem formula_poly (s : Param) (j : Digit → Digit) : PolyMap (formula s j) := by
  have ha : PolyVec (fun x => dx (pencil s x.2) x.1 (axes j)) :=
    PolyVec.eqns s (PolyVec.basis (j 0)) (Poly.snd 0) (Poly.fst 1) (Poly.snd 1)
  have hb : PolyVec (fun x => dz (pencil s x.2) x.1 (axes j)) :=
    PolyVec.eqns s (Poly.fst 0) (Poly.snd 0) (PolyVec.basis (j 1)) (Poly.snd 1)
  have hc : PolyVec (fun x => mixed (pencil s x.2) (axes j)) :=
    PolyVec.eqns s (PolyVec.basis (j 0)) (Poly.snd 0) (PolyVec.basis (j 1)) (Poly.snd 1)
  refine ⟨?_,Poly.snd⟩
  rw [PolyPair,Fin.forall_fin_two]
  exact ⟨PolyVec.combine (Poly.fst 0) (PolyVec.basis _) (hc.det ha) (ha.det hb),
    PolyVec.combine (Poly.fst 1) (PolyVec.basis _) (hb.det hc) (ha.det hb)⟩

def above (s : Param) (y : PPair) := {x : PPair | (x,y) ∈ locus s}

theorem above_eq (s : Param) {y : VPair} (hy : Valid y) :
    above s (proj y) = Fiber (pencil s y) := Set.ext fun _ => projection_iff _ hy

variable {s : Param}

theorem above_rep (s : Param) (y : PPair) :
    above s y = Fiber (pencil s (rep y)) := rfl

def swapFirst (h : Good s) (p : Surface s) : Surface s :=
  ⟨(exchange (above s p.val.2) p.val.1,p.val.2),
    ((pencil_proper h (valid_rep p.val.2)).exchanges
      (show p.val.1 ∈ Fiber (pencil s (rep p.val.2)) from p.property)).1⟩

theorem swapFirst_involutive (h : Good s) : Function.Involutive (swapFirst h) :=
  fun p => Subtype.ext (Prod.ext ((pencil_proper h (valid_rep p.val.2)).involutive
    (show p.val.1 ∈ Fiber (pencil s (rep p.val.2)) from p.property)) rfl)

theorem formula_eq (h : Good s) {p : Surface s} {x : Lift} {j : Digit → Digit}
    (hp : Represents x p) (hj : pivot j x ≠ 0) :
    Represents (formula s j x) (swapFirst h p) := by
  have hh := pencil_proper h hp.second
  have hc : Cut (pencil s x.2) x.1 := hp.equations
  have hm := pivot_ne.mp hj
  refine ⟨hh.residual_valid hp.first hc hm,hp.second,?_⟩
  change (proj (residual (pencil s x.2) x.1 (axes j)),proj x.2) =
    (exchange (above s p.val.2) p.val.1,p.val.2)
  rw [← hp.eq]
  simp only [project,above_eq s hp.second,(hh.residual_exchanges hp.first hc hm).value]

theorem swapFirst_regular (h : Good s) : RegularMap (swapFirst h) := by
  intro x p hp
  obtain ⟨j,hj⟩ := choose_axes hp.first
  exact ⟨pivot j,formula s j,pivot_poly _,formula_poly _ _,pivot_ne.mpr hj,fun _ _ =>
    formula_eq h⟩

end K3HermanRings.Cover
end
