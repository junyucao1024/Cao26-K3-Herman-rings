module

public import K3HermanRings.Residue.Linear
import Mathlib.Tactic

/-!
# The Möbius change of frame

Each derivative contributes a square of the scalar relating the
two normalized lifts, with the ratio of the oriented determinants.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Geometry.PairFrame

open Residue Projective Cover Filter
open scoped Topology

variable (F G : PairFrame)

def crosses (z : Vec) := Transverse (F.lift z) G.m
def transition := G.arg ∘ F.lift
def factor (z : Vec) (i : Digit) := det (G.x i) (G.m i) / det (F.lift z i) (G.m i)
def product (z : Vec) := F.factor G z 0 * F.factor G z 1

variable {F G} {z : Vec}

theorem crosses_iff (F G : PairFrame) (z : Vec) :
    F.crosses G z ↔ G.sees (proj (F.lift z)) := (G.sees_proj (F.valid _)).symm

theorem crosses.event (h : F.crosses G z) : ∀ᶠ u in 𝓝 z, F.crosses G u :=
  (F.lift_diff.continuous.tendsto _).eventually (G.event h)

theorem crosses.lift (h : F.crosses G z) :
    G.lift (F.transition G z) = fun i => F.factor G z i • F.lift z i :=
  funext (G.scale h)

theorem crosses.diff (h : F.crosses G z) : DifferentiableAt ℂ (F.transition G) z :=
  (G.analytic h).differentiableAt.comp z (F.lift_diff z)

theorem crosses.nonzero (h : F.crosses G z) : F.product G z ≠ 0 :=
  mul_ne_zero (div_ne_zero (G.good 0) (h 0)) (div_ne_zero (G.good 1) (h 1))

theorem crosses.factor_diff (h : F.crosses G z) (i : Digit) :
    DifferentiableAt ℂ (fun u => F.factor G u i) z := by
  have hd : Differentiable ℂ (fun u => det (F.lift u i) (G.m i)) := by unfold det; fun_prop
  have hc : AnalyticAt ℂ (fun _ : Vec => det (G.x i) (G.m i)) z := analyticAt_const
  have ha := hd.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ z (Set.mem_univ _)
  exact (hc.div ha (h i)).differentiableAt

theorem crosses.product_diff (h : F.crosses G z) : DifferentiableAt ℂ (F.product G) z :=
  (h.factor_diff 0).mul (h.factor_diff 1)

private theorem fractional (x m y n : Vec) (t : ℂ) (hn : det (x + t • m) n ≠ 0) :
    HasDerivAt (fun u : ℂ => det y (x + u • m) / det (x + u • m) n)
      (det x m * det y n / (det (x + t • m) n)^2) t := by
  have ha : HasDerivAt (fun u : ℂ => det y (x + u • m)) (det y m) t := by
    simpa only [one_mul,det_add_right,det_smul_right] using
      (((hasDerivAt_id' t).mul_const (det y m)).const_add (det y x))
  have hb : HasDerivAt (fun u : ℂ => det (x + u • m) n) (det m n) t := by
    simpa only [one_mul,det_add_left,det_smul_left] using
      (((hasDerivAt_id' t).mul_const (det m n)).const_add (det x n))
  have he : det y m * det (x + t • m) n - det y (x + t • m) * det m n =
      det x m * det y n := by
    simp only [det_add_left,det_smul_left,det_add_right,det_smul_right]
    unfold det
    ring
  exact he ▸ ha.fun_div hb hn

theorem crosses.entry (h : F.crosses G z) (v : Vec) (i : Digit) :
    fderiv ℂ (F.transition G) z v i =
      (det (F.x i) (F.m i) * det (G.x i) (G.m i) / (det (F.lift z i) (G.m i))^2) * v i := by
  have ha := (hasFDerivAt_apply (𝕜 := ℂ) i (F.transition G z)).comp z h.diff.hasFDerivAt
  have hb := (fractional (F.x i) (F.m i) (G.x i) (G.m i) (z i) (h i)).comp_hasFDerivAt z
    (hasFDerivAt_apply (𝕜 := ℂ) i z)
  exact congrArg (fun L : Vec →L[ℂ] ℂ => L v) (ha.unique hb)

theorem crosses.weight (h : F.crosses G z) :
    G.wt * (fderiv ℂ (F.transition G) z).det = F.product G z ^ 2 * F.wt := by
  rw [det_two,det]
  simp only [h.entry,Model.basis_apply,Fin.zero_ne_one,one_ne_zero,ite_false,ite_true,
    mul_one,mul_zero,sub_zero,product,factor,wt]
  ring

end K3HermanRings.Geometry.PairFrame
end
