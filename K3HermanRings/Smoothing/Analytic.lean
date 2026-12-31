module

public import K3HermanRings.Smoothing.Dynamics
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # Analyticity in the original real smoothing parameters and the angles -/

@[expose] public noncomputable section

namespace K3HermanRings.Smoothing

open Projective Model Penteract Graph Deck Set Filter Metric
open scoped Topology Real



theorem analytic_atan (x : ℝ) : AnalyticAt ℝ Real.arctan x := by
  have hc := (Real.cos_arctan_pos x).ne'
  have ha : AnalyticAt ℝ Real.tan (Real.arctan x) := by
    rw [show Real.tan = Real.sin / Real.cos from funext Real.tan_eq_sin_div_cos]
    exact Real.analyticAt_sin.div Real.analyticAt_cos hc
  have hd : deriv Real.tan (Real.arctan x) ≠ 0 := by rw [Real.deriv_tan]; positivity
  have ht : AnalyticAt ℝ (Real.arctan ∘ Real.tan) (Real.arctan x) := by
    apply analyticAt_id.congr
    filter_upwards [Ioo_mem_nhds (Real.neg_pi_div_two_lt_arctan x)
      (Real.arctan_lt_pi_div_two x)] with y hy
    exact (Real.arctan_tan hy.1 hy.2).symm
  simpa using (analyticAt_comp_iff_of_deriv_ne_zero ha hd).mp ht

theorem analytic_frequency (x : Phase) : AnalyticAt ℝ frequency x := by
  refine AnalyticAt.pi (f := fun i (t : Phase) => Real.arctan (t i) / π) fun i => ?_
  have h : AnalyticAt ℝ (fun t : Phase => t i) x := (ContinuousLinearMap.proj i : Phase →L[ℝ] ℝ).analyticAt x
  exact ((analytic_atan _).comp h).div analyticAt_const Real.pi_ne_zero

def param (u : Params) : Params := (u.1,frequency u.2)
def fiber (S : Family) (u : Params) : Param := central u.2 + u.1 • S.v

theorem fiber_eq (S : Family) (u : Params) : smooth S.v (param u) = fiber S u := by
  simp [param,smooth,Penteract.pencil,Model.center,tune_frequency,fiber]

theorem analytic_param (u : Params) : AnalyticAt ℝ param u :=
  analyticAt_fst.prod ((analytic_frequency _).comp analyticAt_snd)

theorem analytic_cpx (x : Phase) : AnalyticAt ℝ cpx x := by
  refine AnalyticAt.pi (f := fun i (t : Phase) => (t i : ℂ)) fun i => ?_
  exact (Complex.ofRealCLM.analyticAt _).comp
    (show AnalyticAt ℝ (fun t : Phase => t i) x from (ContinuousLinearMap.proj i : Phase →L[ℝ] ℝ).analyticAt x)

theorem analytic_real (x : CPhase) : AnalyticAt ℝ real x := by
  refine AnalyticAt.pi (f := fun i (t : CPhase) => (t i).re) fun i => ?_
  exact (Complex.reCLM.analyticAt _).comp
    (show AnalyticAt ℝ (fun t : CPhase => t i) x from (ContinuousLinearMap.proj i : CPhase →L[ℝ] ℂ).analyticAt x)

theorem analytic_extend (u : Params) : AnalyticAt ℝ extend u :=
  ((Complex.ofRealCLM.analyticAt _).comp analyticAt_fst).prod ((analytic_cpx _).comp analyticAt_snd)

variable {u : Params} {G : Charts} {S : Family} {v : Param} {side : Side}
  {a : Phase} {ε : ℝ}

theorem analytic_delta (h : PairAt v side a ε G (param u)) (b : Bool) (x : Phase) :
    AnalyticAt ℝ (fun z : Params × Phase => shiftLift G b (param z.1) z.2) (u,x) := by
  have ha := (analytic h b _ (cpx_mem (by norm_num) x)).restrictScalars (𝕜 := ℝ)
  have he : AnalyticAt ℝ (fun z : Params × Phase => (extend (param z.1),cpx z.2)) (u,x) :=
    (((analytic_extend _).comp (analytic_param _)).comp analyticAt_fst).prod
      ((analytic_cpx _).comp analyticAt_snd)
  exact (analytic_real _).comp (ha.comp_of_eq he rfl)

def left (S : Family) (b : Bool) (z : Params × Phase) :=
  z.2 - shiftLift S.left b (param z.1) z.2

def right (S : Family) (b : Bool) (z : Params × Phase) :=
  z.2 + shiftLift S.right b (param z.1) z.2

variable (h : S.Ready (param u)) (b : Bool) (x : Phase)

include h in
theorem analytic_left : AnalyticAt ℝ (left S b) (u,x) :=
  analyticAt_snd.sub (analytic_delta h.xz b x)

include h in
theorem analytic_right : AnalyticAt ℝ (right S b) (u,x) :=
  analyticAt_snd.add (analytic_delta h.yw b x)

theorem left_tor : tor (left S b (u,x)) = g h b (tor x) := by
  change _ = forward S (param u) b (tor x)
  rw [forward,delta_tor h.xz]; rfl

theorem right_tor : tor (right S b (u,x)) = (g h b).symm (tor x) := by
  change _ = backward S (param u) b (tor x)
  rw [backward,delta_tor h.yw]; rfl

end K3HermanRings.Smoothing
end
