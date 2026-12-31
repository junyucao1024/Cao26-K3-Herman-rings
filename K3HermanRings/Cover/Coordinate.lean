module

public import K3HermanRings.Cover.Determinant
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic

/-!
# A single affine coordinate containing a whole fiber

The coefficient at infinity is nonzero on a principal open of the
base. Dividing by it gives the relation t² = a + b t. The kernel
coordinate is recovered uniquely, including at a double root.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Cover

open Projective Set

variable {F : System}

structure Coordinate (F : System) where
  x : Vec
  u : Vec
  independent : det x u ≠ 0
  leading : quad F u ≠ 0

theorem Proper.coordinate (h : Proper F) : Nonempty (Coordinate F) := by
  obtain ⟨u,hu⟩ := h.quad_nonzero
  obtain ⟨x,hx⟩ := exists_other (h.quad_away hu)
  exact ⟨⟨x,u,by rw [det_swap]; exact neg_ne_zero.mpr hx,hu⟩⟩

namespace Coordinate

variable (C : Coordinate F)

def a := -quad F C.x / quad F C.u
def b := -polar F C.x C.u / quad F C.u
def atParam (t : ℂ) := C.x + t • C.u
def Root := {t : ℂ // t*t = C.a • (1:ℂ) + C.b • t}

theorem monic (h : Bilinear F) (t : ℂ) :
    quad F (C.atParam t) = quad F C.u * (t*t - (C.a + C.b*t)) := by
  rw [atParam,h.affine,a,b]
  have := C.leading
  field_simp
  ring

theorem root_iff (h : Bilinear F) (t : ℂ) :
    quad F (C.atParam t) = 0 ↔ t*t = C.a • (1:ℂ) + C.b • t := by
  rw [C.monic h,mul_eq_zero,or_iff_right C.leading,sub_eq_zero,smul_eq_mul,mul_one,smul_eq_mul]

theorem at_ne (t : ℂ) : C.atParam t ≠ 0 := by
  intro hz
  apply C.independent
  simpa [atParam,det_add_left,det_smul_left] using congrArg (fun z => det z C.u) hz

theorem at_injective : Function.Injective (fun t => point (C.atParam t)) := by
  intro s t he
  have h := (point_eq (C.at_ne s) (C.at_ne t)).mp he
  have hh : (t-s) * det C.x C.u = 0 := by
    simp only [atParam,det_add_left,det_add_right,det_smul_left,det_smul_right,det_self,
      det_swap C.u C.x] at h
    linear_combination h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right C.independent)).symm

theorem of_quad (h : Bilinear F) {v : Vec} (hv : v ≠ 0) (he : quad F v = 0) :
    ∃ t : C.Root, point (C.atParam t.val) = point v := by
  obtain ⟨r,k,hv'⟩ := decompose C.independent v
  have hr : r ≠ 0 := by
    intro hr
    rw [hv',h.quad_expand,hr] at he
    have hk : k = 0 := by simpa [C.leading] using he
    exact hv (by simp [hv',hr,hk])
  have hd : v = r • C.atParam (k/r) := by
    rw [atParam,smul_add,smul_smul,mul_div_cancel₀ _ hr,← hv']
  have hq : quad F (C.atParam (k/r)) = 0 := by
    have hh := h.quad_expand (C.atParam (k/r)) 0 r 0
    simp only [zero_smul,add_zero,mul_zero,zero_mul,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow] at hh
    rw [hd,hh] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hr)
  exact ⟨⟨k/r,(C.root_iff h _).mp hq⟩,by
    change point (C.atParam (k/r)) = point v
    rw [hd,point_smul hr (C.at_ne _)]⟩

theorem point_exists (h : Bilinear F) (t : C.Root) :
    ∃ p : ↥(Fiber F), p.val 0 = point (C.atParam t.val) := by
  obtain ⟨z,hz,he⟩ := (h.quad_kernel _).mp ((C.root_iff h _).mpr t.property)
  have hw : Valid ![C.atParam t.val,z] := Fin.forall_fin_two.mpr ⟨C.at_ne _,hz⟩
  exact ⟨⟨_,(h.fiber_iff hw).mpr he⟩,rfl⟩

def ofRoot (h : Proper F) (t : C.Root) := (C.point_exists h.toBilinear t).choose

theorem ofRoot_fst (h : Proper F) (t : C.Root) :
    (C.ofRoot h t).val 0 = point (C.atParam t.val) := (C.point_exists h.toBilinear t).choose_spec

theorem point_ext (h : Proper F) {p q : ↥(Fiber F)} (he : p.val 0 = q.val 0) : p = q := by
  by_contra hn
  have hd := h.same_or_ne (valid_rep p.val) (valid_rep q.val) p.property q.property
    (by rw [proj_rep,proj_rep]; exact Subtype.val_injective.ne hn) 0
  rw [rep,rep,he,det_self] at hd
  exact hd rfl

theorem bijective (h : Proper F) : Function.Bijective (C.ofRoot h) := by
  constructor
  · intro s t he
    exact Subtype.ext (C.at_injective ((C.ofRoot_fst h s).symm.trans
      ((congrArg (fun p : ↥(Fiber F) => p.val 0) he).trans (C.ofRoot_fst h t))))
  · intro p
    have hq := (h.toBilinear.quad_kernel (rep p.val 0)).mpr
      ⟨rep p.val 1,valid_rep p.val 1,p.property⟩
    obtain ⟨t,ht⟩ := C.of_quad h.toBilinear (valid_rep _ _) hq
    rw [rep,point_rep] at ht
    exact ⟨t,point_ext h ((C.ofRoot_fst h t).trans ht)⟩

def equiv (h : Proper F) : C.Root ≃ ↥(Fiber F) :=
  Equiv.ofBijective _ (C.bijective h)

end Coordinate
end K3HermanRings.Cover
end
