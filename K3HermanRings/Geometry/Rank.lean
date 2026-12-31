module

public import K3HermanRings.Cover.Projection
public import K3HermanRings.Projective.Holomorphic
import Mathlib.Tactic

/-!
# From a deficient Jacobian to a critical tensor

At a common zero the four radial derivatives vanish. A covector
killing the other four derivatives therefore gives a fifth projective
coordinate at which every first derivative of the tensor vanishes.
-/

public noncomputable section

namespace K3HermanRings.Geometry

open Projective Cover Model Penteract

private theorem covector (s : Param) (x y z w t : Vec)
    (ht : det t (equations (baseChange s) x y z w) = 0) :
    form (baseChange s) x y z w ![-t 1,t 0] = 0 := by
  rw [form_coordinates]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold det at ht
  linear_combination ht

private theorem extend (F : System) (hF : Bilinear F) (x m : VPair)
    (hx : Cut F x) (hm : Transverse x m) (t : Vec)
    (h₀ : det t (dx F x m) = 0) (h₁ : det t (dz F x m) = 0) (a : Vec) :
    det t (F a (x 1)) = 0 ∧ det t (F (x 0) a) = 0 := by
  unfold dx at h₀
  unfold dz at h₁
  unfold Cut at hx
  constructor
  · obtain ⟨b,c,rfl⟩ := decompose (hm 0) a
    rw [hF.left,hx,smul_zero,zero_add,det_smul_right,h₀,mul_zero]
  · obtain ⟨b,c,rfl⟩ := decompose (hm 1) a
    rw [hF.right,hx,smul_zero,zero_add,det_smul_right,h₁,mul_zero]

variable {s : Param} {x y m n : VPair}

theorem no_annihilator (h : Good s) (hx : Valid x) (hy : Valid y)
    (he : eqns s x y = 0) (hm : Transverse x m) (hn : Transverse y n)
    (t : Vec) (ht : t ≠ 0)
    (h₀ : det t (dx (pencil s y) x m) = 0)
    (h₁ : det t (dz (pencil s y) x m) = 0)
    (h₂ : det t (dx (pencil (transpose s) x) y n) = 0)
    (h₃ : det t (dz (pencil (transpose s) x) y n) = 0) : False := by
  let e : Vec := ![-t 1,t 0]
  have he' : e ≠ 0 := by
    intro hzero
    have h₀ : -t 1 = 0 := congrFun hzero 0
    have h₁ : t 0 = 0 := congrFun hzero 1
    exact ht (funext (Fin.forall_fin_two.mpr ⟨h₁,neg_eq_zero.mp h₀⟩))
  apply h.1
  refine ⟨_,proper_five (hx 0) (hy 0) (hx 1) (hy 1) he',?_⟩
  intro i a
  have ha := extend _ (pencil_bilinear s y) _ _ he hm _ h₀ h₁ a
  have hb := extend _ (pencil_bilinear (transpose s) x) _ _
    ((transpose_eqns s y x).trans he) hn _ h₂ h₃ a
  simp only [pencil,transpose_eqns] at hb
  fin_cases i
  · have hh : Function.update ![x 0,y 0,x 1,y 1,e] 0 a = ![a,y 0,x 1,y 1,e] := by
      funext i; fin_cases i <;> rfl
    change contract _ (Function.update ![x 0,y 0,x 1,y 1,e] (0 : Slot) a) = 0
    rw [hh]
    exact covector s a (y 0) (x 1) (y 1) t ha.1
  · have hh : Function.update ![x 0,y 0,x 1,y 1,e] 1 a = ![x 0,a,x 1,y 1,e] := by
      funext i; fin_cases i <;> rfl
    change contract _ (Function.update ![x 0,y 0,x 1,y 1,e] (1 : Slot) a) = 0
    rw [hh]
    exact covector s (x 0) a (x 1) (y 1) t hb.1
  · have hh : Function.update ![x 0,y 0,x 1,y 1,e] 2 a = ![x 0,y 0,a,y 1,e] := by
      funext i; fin_cases i <;> rfl
    change contract _ (Function.update ![x 0,y 0,x 1,y 1,e] (2 : Slot) a) = 0
    rw [hh]
    exact covector s (x 0) (y 0) a (y 1) t ha.2
  · have hh : Function.update ![x 0,y 0,x 1,y 1,e] 3 a = ![x 0,y 0,x 1,a,e] := by
      funext i; fin_cases i <;> rfl
    change contract _ (Function.update ![x 0,y 0,x 1,y 1,e] (3 : Slot) a) = 0
    rw [hh]
    exact covector s (x 0) (y 0) (x 1) a t hb.2
  · have hh : Function.update ![x 0,y 0,x 1,y 1,e] 4 a = ![x 0,y 0,x 1,y 1,a] := by
      funext i; fin_cases i <;> rfl
    change contract _ (Function.update ![x 0,y 0,x 1,y 1,e] (4 : Slot) a) = 0
    rw [hh]
    exact (meets_iff _ _ _ _ _).mp he a

theorem two_columns (h : Good s) (hx : Valid x) (hy : Valid y)
    (he : eqns s x y = 0) (hm : Transverse x m) (hn : Transverse y n) :
    det (dx (pencil s y) x m) (dz (pencil s y) x m) ≠ 0 ∨
    det (dx (pencil s y) x m) (dx (pencil (transpose s) x) y n) ≠ 0 ∨
    det (dx (pencil s y) x m) (dz (pencil (transpose s) x) y n) ≠ 0 := by
  have ht : dx (pencil s y) x m ≠ 0 :=
    (pencil_proper h hy).first_nonzero (hx 1) he (hm 0)
  by_contra! hzero
  exact no_annihilator h hx hy he hm hn _ ht (det_self _) hzero.1 hzero.2.1 hzero.2.2

end K3HermanRings.Geometry
end
