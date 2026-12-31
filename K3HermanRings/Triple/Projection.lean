module

public import K3HermanRings.Geometry.Jacobian
public import K3HermanRings.Cover.Determinant
import Mathlib.Tactic

/-! # Elimination and the forgetful map -/

@[expose] public noncomputable section

namespace K3HermanRings.Triple

open Projective Model Penteract Cover Geometry Set Filter Metric
open scoped Topology Real

variable {s : Param}

abbrev Base := PLine × PPair
def eqn (s : Param) (x : Vec) (y : VPair) := quad (Cover.pencil s y) x
def variety (s : Param) := {p : Base | eqn s p.1.rep (rep p.2) = 0}

theorem scale (s : Param) (x : Vec) (y : VPair) (a : ℂ) (b : Vec) :
    eqn s (a • x) (fun i => b i • y i) = (a * b 0 * b 1)^2 * eqn s x y := by
  have he (z : Vec) : Cover.pencil s (fun i => b i • y i) (a • x) z =
      (a * b 0 * b 1) • Cover.pencil s y x z := by
    simpa [Cover.pencil,show (fun i : Digit => ![a,(1:ℂ)] i • ![x,z] i) = ![a • x,z]
      from funext (Fin.forall_fin_two.mpr ⟨rfl,one_smul _ _⟩)] using
        eqns_scale s ![x,z] y ![a,1] b
  rw [eqn,quad,he,he,det_smul_left,det_smul_right,eqn,quad,sq]
  ring

theorem zero {x : Vec} {y : VPair} (hx : x ≠ 0) (hy : Valid y) :
    (point x,proj y) ∈ variety s ↔ eqn s x y = 0 := by
  obtain ⟨a,ha,hx'⟩ := represents hx rfl
  obtain ⟨b,hb,hy'⟩ := scale_rep hy rfl
  change eqn s (point x).rep (rep (proj y)) = 0 ↔ _
  rw [hx',hy',scale,mul_eq_zero,or_iff_right (pow_ne_zero _ (mul_ne_zero (mul_ne_zero ha
    (hb 0)) (hb 1)))]

def forget (p : Surface s) : ↥(variety s) :=
  ⟨(p.val.1 0,p.val.2),((pencil_bilinear s _).quad_kernel _).mpr
    ⟨_,(p.val.1 1).rep_ne_zero,p.property⟩⟩

theorem onto (s : Param) : Function.Surjective (forget (s := s)) := by
  rintro ⟨⟨x,y⟩,he⟩
  obtain ⟨z,hz,h⟩ := ((pencil_bilinear s (rep y)).quad_kernel x.rep).mp he
  let w := ![x.rep,z]
  have hw : Valid w := Fin.forall_fin_two.mpr ⟨x.rep_ne_zero,hz⟩
  refine ⟨⟨(proj w,y),((pencil_bilinear s (rep y)).fiber_iff hw).mpr h⟩,
    Subtype.ext (Prod.ext (point_rep x) rfl)⟩

theorem injective (h : Good s) : Function.Injective (forget (s := s)) := by
  rintro ⟨⟨x,y⟩,hp⟩ ⟨⟨u,v⟩,hq⟩ he
  obtain ⟨ha,rfl⟩ := Prod.mk.inj (show (x 0,y) = (u 0,v)
    from congrArg Subtype.val he)
  apply Subtype.ext
  refine Prod.ext (funext (Fin.forall_fin_two.mpr ⟨ha,?_⟩)) rfl
  have hx : Cover.pencil s (rep y) (x 0).rep (x 1).rep = 0 := hp
  rw [ha] at hx
  have ht := (pencil_proper h (valid_rep y)).unique_right (u 0).rep_ne_zero hx
    (show Cover.pencil s (rep y) (u 0).rep (u 1).rep = 0 from hq)
  simpa only [point_rep] using (point_eq (x 1).rep_ne_zero (u 1).rep_ne_zero).mpr ht

def homeo (h : Good s) : Surface s ≃ₜ ↥(variety s) :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective forget ⟨injective h,onto s⟩)
    ((((continuous_apply 0).comp continuous_subtypeVal.fst).prodMk
      continuous_subtypeVal.snd).subtype_mk _)

@[simp] theorem homeo_forget (h : Good s) (p : Surface s) :
    homeo h p = forget p := rfl

end K3HermanRings.Triple
end
