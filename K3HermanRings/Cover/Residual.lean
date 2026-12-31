module

public import K3HermanRings.Cover.Bilinear
import Mathlib.Tactic

/-!
# The residual point of a fiber

Write A, B, C for the two linear terms and the mixed term in a
bilinear expansion at a point on the surface. The three signed minors
of [A B C] give a polynomial formula for the other point. At a double
point this formula returns the original point. No division by the
Jacobian is needed.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Cover

open Projective

variable (F : System) (w m : VPair)

def dx := F (m 0) (w 1)
def dz := F (w 0) (m 1)
def mixed := F (m 0) (m 1)
def jac := det (dx F w m) (dz F w m)
def alpha := det (mixed F m) (dx F w m)
def beta := det (dz F w m) (mixed F m)

def residual : VPair :=
  ![alpha F w m • w 0 + jac F w m • m 0, beta F w m • w 1 + jac F w m • m 1]

variable {F w m} {n : VPair}

theorem Bilinear.residual_cut (h : Bilinear F) (he : Cut F w) (m : VPair) :
    Cut F (residual F w m) := by
  simp only [Cut,residual,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [h.expand he]
  have he' := congrArg ((jac F w m) • ·)
    (det_relation (dx F w m) (dz F w m) (mixed F m))
  rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_zero] at he'
  rw [mul_comm (alpha F w m)]
  exact he'

theorem Proper.residual_valid (h : Proper F) (hw : Valid w) (he : Cut F w)
    (hm : Transverse w m) : Valid (residual F w m) := by
  have ha : dx F w m ≠ 0 := h.first_nonzero (hw 1) he (hm 0)
  have hb : dz F w m ≠ 0 := h.second_nonzero (hw 0) he (hm 1)
  rw [Valid,Fin.forall_fin_two]
  simp only [residual,Matrix.cons_val_zero,Matrix.cons_val_one]
  constructor
  · intro hn
    obtain ⟨hα,hj⟩ := det_independent (hm 0) hn
    have hs : det (dx F w m) (mixed F m) ≠ 0 :=
      h.spanning he (hm 0) (hm 1) _ ha (det_self _) hj
    exact hs (by rw [det_swap,show det _ _ = 0 from hα,neg_zero])
  · intro hn
    obtain ⟨hβ,hj⟩ := det_independent (hm 1) hn
    apply h.spanning he (hm 0) (hm 1) _ hb _ (det_self _) hβ
    rw [det_swap,neg_eq_zero]
    exact hj

theorem residual_unique (h : Proper F) (hw : Valid w) (he : Cut F w)
    (hm : Transverse w m) (hn : Valid n) (hf : Cut F n) (hne : proj w ≠ proj n) :
    proj n = proj (residual F w m) := by
  obtain ⟨a,b,hx⟩ := decompose (hm 0) (n 0)
  obtain ⟨c,d,hz⟩ := decompose (hm 1) (n 1)
  have hd := h.same_or_ne hw hn he hf hne
  have hb : b ≠ 0 := by
    intro hb
    have hi := hd 0
    rw [hx,hb,zero_smul,add_zero,det_smul_right,det_self,mul_zero] at hi
    exact hi rfl
  have hd' : d ≠ 0 := by
    intro hd'
    have hi := hd 1
    rw [hz,hd',zero_smul,add_zero,det_smul_right,det_self,mul_zero] at hi
    exact hi rfl
  have hsum : (b*c) • dx F w m + (a*d) • dz F w m + (b*d) • mixed F m = 0 := by
    rw [Cut,hx,hz,h.toBilinear.expand he] at hf
    exact hf
  have h₀ : a * jac F w m = b * alpha F w m := by
    have hh := congrArg (fun y => det (dx F w m) y) hsum
    simp only [det_add_right,det_smul_right,det_self,mul_zero,zero_add,det_zero_right,
      det_swap (dx F w m) (mixed F m)] at hh
    apply mul_left_cancel₀ hd'
    unfold jac alpha
    linear_combination hh
  have h₁ : c * jac F w m = d * beta F w m := by
    have hh := congrArg (fun y => det y (dz F w m)) hsum
    simp only [det_add_left,det_smul_left,det_self,mul_zero,add_zero,det_zero_left,
      det_swap (mixed F m) (dz F w m)] at hh
    apply mul_left_cancel₀ hb
    unfold jac beta
    linear_combination hh
  rw [proj_eq hn (h.residual_valid hw he hm),Fin.forall_fin_two]
  simp only [residual,Matrix.cons_val_zero,Matrix.cons_val_one,hx,hz,
    det_add_left,det_add_right,det_smul_left,det_smul_right,det_self,
    det_swap (m 0) (w 0),det_swap (m 1) (w 1)]
  constructor
  · linear_combination det (w 0) (m 0) * h₀
  · linear_combination det (w 1) (m 1) * h₁

theorem residual_eq_self (h : Proper F) (hw : Valid w) (he : Cut F w)
    (hm : Transverse w m) : proj w = proj (residual F w m) ↔ jac F w m = 0 := by
  rw [proj_eq hw (h.residual_valid hw he hm),Fin.forall_fin_two]
  simp [residual,det_add_right,det_smul_right,hm 0,hm 1]

end K3HermanRings.Cover
end
