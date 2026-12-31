module

public import K3HermanRings.Rotation.Primitive
import Mathlib.Tactic

/-!
# Holomorphic generators from joint continuity

Inverting the time primitive turns the difference of endpoint values
into the derivative at zero. This works on a whole neighborhood with
one fixed interval and one inverse germ.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Rotation

open Filter Set Geometry Residue Function
open scoped Topology

theorem analytic_apply {g : CPhase → EndV} {f : CPhase → CPhase} {z : CPhase}
    (hg : AnalyticAt ℂ g z) (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun y => g y (f y)) z := by
  have ha : Differentiable ℂ (fun x : EndV × CPhase => x.1 x.2) := by fun_prop
  exact (ha.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ _ (mem_univ _)).comp
    (hg.prod hf)

def generator (F : Family) (z : CPhase) := deriv (fun t : ℝ => F t z) 0

namespace LocalFlow

variable {F : Family} {I : Set ℝ} {W : Set CPhase} {z : CPhase} (h : LocalFlow F I W)
include h

theorem formula (hz : z ∈ W) : ∃ g : CPhase → CPhase, AnalyticAt ℂ g z ∧
    ∀ᶠ y in 𝓝 z, HasDerivAt (fun t : ℝ => F t y) (g y) 0 := by
  obtain ⟨d,hd,hi⟩ := h.regular_primitive hz
  have ha := h.hol_primitive hd hz
  obtain ⟨H,hH,_,hl,_⟩ := analytic_inverse ha hi
  refine ⟨fun y => fderiv ℂ H (primitive F d y) (F d y - y),
    analytic_apply (hH.fderiv.comp ha) ((h.hol d (hd right_mem_uIcc) z hz).sub
      analyticAt_id),?_⟩
  filter_upwards [h.space.eventually_mem hz,eventually_eventually_nhds.mpr hl,
    ha.continuousAt.tendsto.eventually hH.eventually_analyticAt] with y hy he hk
  have ht : Tendsto (fun t => F t y) (𝓝 0) (𝓝 y) := by
    simpa only [h.identity _ hy] using (h.curve h.zero hy).tendsto
  have hh : HasFDerivAt H (fderiv ℂ H (primitive F d y)) (primitive F d (F 0 y)) := by
    rw [h.identity _ hy]
    exact hk.differentiableAt.hasFDerivAt
  exact ((hh.restrictScalars ℝ).comp_hasDerivAt 0
    (h.flow_deriv hd hy)).congr_of_eventuallyEq ((ht.eventually he).mono fun _ e => e.symm)

theorem has_generator (hz : z ∈ W) : HasDerivAt (fun t : ℝ => F t z) (generator F z) 0 := by
  obtain ⟨g,_,hg⟩ := h.formula hz
  rw [generator,hg.self_of_nhds.deriv]
  exact hg.self_of_nhds

theorem generator_analytic (hz : z ∈ W) : AnalyticAt ℂ (generator F) z := by
  obtain ⟨g,ha,hg⟩ := h.formula hz
  exact ha.congr (hg.mono fun _ hw => hw.deriv.symm)

end LocalFlow

end K3HermanRings.Rotation
end
