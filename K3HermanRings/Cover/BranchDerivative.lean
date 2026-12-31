module

public import K3HermanRings.Geometry.Connected
import Mathlib.Tactic

/-!
# The first variation of the discriminant

At a double root the term from the derivative of the squared middle
coefficient vanishes. Only the variation of the constant coefficient
remains. This calculation works in any transverse frames.
-/

public noncomputable section

namespace K3HermanRings.Cover

open Projective

variable {F : System} {w m : VPair}

theorem Proper.jac_zero (h : Proper F) (he : Cut F w) (hd : disc F = 0) (m : VPair) :
    jac F w m = 0 := by
  rw [← sq_eq_zero_iff,← h.toBilinear.disc_jac he,hd,mul_zero]

theorem Proper.leading_ne (h : Proper F) (hw : Valid w) (he : Cut F w)
    (hd : disc F = 0) (hm : Transverse w m) : quad F (m 0) ≠ 0 := by
  have hn : dx F w m ≠ 0 := h.first_nonzero (hw 1) he (hm 0)
  have hh := h.spanning he (hm 0) (hm 1) _ hn (det_self _) (h.jac_zero he hd m)
  unfold dx at hh
  rw [h.toBilinear.minor] at hh
  exact right_ne_zero_of_mul hh

theorem Proper.first_variation (h : Proper F) (hw : Valid w) (he : Cut F w)
    (hd : disc F = 0) (hm : Transverse w m) (D : System)
    (hb : ∀ t : ℂ, Bilinear (F + t • D))
    (h' : HasDerivAt (fun t : ℂ => disc (F + t • D)) 0 0) :
    det (dz F w m) (D (w 0) (w 1)) = 0 := by
  let a (t : ℂ) := polar (F + t • D) (w 0) (m 0)
  let b (t : ℂ) := quad (F + t • D) (m 0)
  let c (t : ℂ) := det (D (w 0) (w 1)) ((F + t • D) (w 0) (m 1))
  have ha : Differentiable ℂ a := by unfold a polar det; simp only [Pi.add_apply,Pi.smul_apply]; fun_prop
  have hb' : Differentiable ℂ b := by unfold b quad det; simp only [Pi.add_apply,Pi.smul_apply]; fun_prop
  have hc : Differentiable ℂ c := by unfold c det; simp only [Pi.add_apply,Pi.smul_apply]; fun_prop
  have ha₀ : a 0 = 0 := by
    have hp := h.toBilinear.polar (w 0) (m 0) (w 1) (m 1)
    rw [show F _ _ = 0 from he,det_zero_left,zero_add,show det (F (m 0) (w 1)) (F (w 0) (m 1)) = 0 from h.jac_zero he hd m,
      mul_eq_zero,or_iff_right (hm 1)] at hp
    simpa [a] using hp
  have hb₀ : b 0 ≠ 0 := by simpa [b] using h.leading_ne hw he hd hm
  have hh : (fun t : ℂ =>
      det (w 1) (m 1) * (a t * a t) - 4 * (t * c t) * b t) =
      fun t : ℂ => (det (w 1) (m 1) * det (w 0) (m 0)^2) * disc (F + t • D) := by
    funext t
    have hc' : t * c t = det (w 1) (m 1) * quad (F + t • D) (w 0) := by
      rw [← (hb t).minor]
      have hz : (F + t • D) (w 0) (w 1) = t • D (w 0) (w 1) := by
        simp only [Pi.add_apply,Pi.smul_apply,show F _ _ = 0 from he,zero_add]
      rw [hz,det_smul_left]
    rw [hc',mul_assoc (det (w 1) (m 1)),← (hb t).delta]
    unfold a b delta
    ring
  have hl := (((ha 0).hasDerivAt.fun_mul (ha 0).hasDerivAt).const_mul (det (w 1) (m 1))).sub
    ((((hasDerivAt_id' (0:ℂ)).fun_mul (hc 0).hasDerivAt).const_mul (4:ℂ)).fun_mul (hb' 0).hasDerivAt)
  have hr := h'.const_mul (det (w 1) (m 1) * det (w 0) (m 0)^2)
  rw [← hh] at hr
  have hv := hl.unique hr
  have hcz : c 0 = 0 := by simpa [ha₀,hb₀] using hv
  rw [det_swap]
  simpa [c,dz] using hcz

end K3HermanRings.Cover
end
