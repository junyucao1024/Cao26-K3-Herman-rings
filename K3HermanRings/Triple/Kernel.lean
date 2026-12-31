module

public import K3HermanRings.Triple.Projection
import Mathlib.Tactic

/-! # The inverse morphism on the two nonzero-row opens -/

@[expose] public noncomputable section

namespace K3HermanRings.Triple

open Projective Model Penteract Cover Geometry Set Filter Metric
open scoped Topology Real

variable {s : Param}

def kernel (s : Param) (i : Digit) (x : Vec) (y : VPair) : Vec :=
  ![Cover.pencil s y x (basis 1) i,-Cover.pencil s y x (basis 0) i]

theorem columns_poly (s : Param) (k : Digit) :
    PolyVec (fun u => Cover.pencil s u.2 (u.1 0) (basis k)) :=
  PolyVec.eqns s (Poly.fst 0) (Poly.snd 0) (PolyVec.basis _) (Poly.snd 1)

theorem kernel_poly (s : Param) (i : Digit) :
    PolyVec (fun u => kernel s i (u.1 0) u.2) := by
  unfold PolyVec
  rw [Fin.forall_fin_two]
  refine ⟨columns_poly s 1 i,?_⟩
  change Poly (fun u => -Cover.pencil s u.2 (u.1 0) (basis 0) i)
  simpa only [Complex.ofReal_zero,zero_sub] using (Poly.const 0).sub (columns_poly s 0 i)

theorem det_row (s : Param) (i : Digit) (x : Vec) (y : VPair) (z : Vec) :
    det (kernel s i x y) z = Cover.pencil s y x z i := by
  rw [(pencil_bilinear s y).columns x z]
  simp [det,kernel]; ring

theorem cover (h : Good s) {x : Vec} {y : VPair} (hx : x ≠ 0) (hy : Valid y) :
    ∃ i, kernel s i x y ≠ 0 := by
  obtain ⟨z,hz⟩ := (pencil_proper h hy).first x hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  exact ⟨i,fun he => hi (by rw [← det_row,he,det_zero_left]; rfl)⟩

theorem kernel_cut {x : Vec} {y : VPair} (he : eqn s x y = 0) (i : Digit) :
    Cover.pencil s y x (kernel s i x y) = 0 := by
  obtain ⟨z,hz,he⟩ := ((pencil_bilinear s y).quad_kernel _).mp he
  have hd : det (kernel s i x y) z = 0 := (det_row _ _ _ _ _).trans (congrFun he i)
  obtain ⟨c,hc⟩ := (det_span hz).mp hd
  rw [← hc]
  simpa only [one_smul,one_mul,he,smul_zero] using (pencil_bilinear s y).scale 1 c x z

/-- The inverse is defined by the real formulas above on each open
where the output vector is nonzero. The discarded input is arbitrary. -/
theorem inverse (h : Good s) (p : ↥(variety s)) {x : Vec} {y : VPair}
    (hx : x ≠ 0) (hy : Valid y) (he : (point x,proj y) = p.val)
    (i : Digit) (hi : kernel s i x y ≠ 0) :
    Represents (![x,kernel s i x y],y) ((homeo h).symm p) := by
  have hw : Valid ![x,kernel s i x y] := Fin.forall_fin_two.mpr ⟨hx,hi⟩
  have hc := kernel_cut ((zero (s := s) hx hy).mp (he.symm ▸ p.property)) i
  let q : Surface s := ⟨(proj ![x,kernel s i x y],proj y),(locus_iff s hw hy).mpr hc⟩
  have hq : homeo h q = p := Subtype.ext he
  rw [← hq,Homeomorph.symm_apply_apply]
  exact ⟨hw,hy,rfl⟩

end K3HermanRings.Triple
end
