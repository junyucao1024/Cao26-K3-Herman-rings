module

public import K3HermanRings.Smoothing.Analytic
import Mathlib.Tactic

/-! # Jointly analytic lifts of the return map and its inverse -/

@[expose] public noncomputable section

namespace K3HermanRings.Smoothing

open Projective Model Penteract Graph Deck Set Filter Metric
open scoped Topology Real



def iterateLift (S : Family) (b : Bool) (z : Params × Phase) :=
  right S (!b) (z.1,left S b z)

variable {S : Family} {u : Params} (h : S.Ready (param u))

include h in
theorem analytic_iterate (b : Bool) (x : Phase) :
    AnalyticAt ℝ (iterateLift S b) (u,x) :=
  (analytic_right h (!b) (left S b (u,x))).comp_of_eq
    (analyticAt_fst.prod (analytic_left h b x)) rfl

theorem iterate_tor (x : Phase) :
    tor (iterateLift S false (u,x)) = f h (tor x) := by
  rw [iterateLift,right_tor h,left_tor h]
  rfl

theorem inverse_tor (x : Phase) :
    tor (iterateLift S true (u,x)) = (f h).symm (tor x) := by
  rw [iterateLift,right_tor h,left_tor h]
  rfl

include h in
/-- The angular expression on which we apply Herman's theorem is the
actual return along the two real graphs. -/
theorem perturb (x : Phase) :
    cpx (iterateLift S false (u,x)) = cpx x + cpx S.a + S.perturb (param u) (cpx x) := by
  simp only [iterateLift,right,left,cpx_add,cpx_diff h.yw,cpx_sub,cpx_diff h.xz,Bool.not_false]
  simp only [Family.perturb,Family.other,pick,ite_true,Bool.false_eq_true,ite_false]
  abel

/-- Translation by the constant vector a (in turns). -/
def translate (a : Phase) : TwoTorus ≃ₜ TwoTorus where
  toFun x := x + tor a
  invFun x := x - tor a
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := continuous_id.add continuous_const
  continuous_invFun := continuous_id.sub continuous_const

/-- An isotopy with parameter-analytic lifts in both directions. -/
def Isotopic (d : TwoTorus ≃ₜ TwoTorus) :=
  ∃ L R : ℝ × Phase → Phase, ∀ r ∈ Icc (0:ℝ) 1, ∃ F : TwoTorus ≃ₜ TwoTorus,
    (r = 0 → F = Homeomorph.refl _) ∧ (r = 1 → F = d) ∧ ∀ x : Phase,
    AnalyticAt ℝ L (r,x) ∧ AnalyticAt ℝ R (r,x) ∧
    tor (L (r,x)) = F (tor x) ∧ tor (R (r,x)) = F.symm (tor x)

def along (u : Params) (r : ℝ) : Params := (r * u.1,u.2)

def correction (u : Params) (r : ℝ) := (r-1) • frequency u.2

theorem along_analytic (u : Params) (r : ℝ) : AnalyticAt ℝ (along u) r :=
  (analyticAt_id.mul analyticAt_const).prod analyticAt_const

theorem correction_analytic (u : Params) (r : ℝ) : AnalyticAt ℝ (correction u) r :=
  (analyticAt_id.sub analyticAt_const).smul analyticAt_const

end K3HermanRings.Smoothing
end
