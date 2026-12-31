module

public import K3HermanRings.Rotation.Family
import Mathlib.Tactic

/-!
# Integrating a continuous local flow for a short time

The derivative of the primitive in the spatial variable approaches
the identity after division by the time interval. The derivative
along the flow is a difference of endpoint values.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Rotation

open Set Function Filter MeasureTheory intervalIntegral Residue
open scoped Topology

def primitive (F : Family) (d : ℝ) (z : CPhase) := ∫ s in (0:ℝ)..d, F s z

namespace LocalFlow

variable {F : Family} {I : Set ℝ} {W : Set CPhase} {z : CPhase} {d : ℝ} (h : LocalFlow F I W)

include h

theorem spatial_curve (hz : z ∈ W) (s : ℝ) (hs : s ∈ I) :
    ContinuousAt (fun t => fderiv ℂ (F t) z) s :=
  (h.spatial hs hz).comp (f := fun t => (t,z)) (continuousAt_id.prodMk_nhds continuousAt_const)

theorem primitive_deriv (hd : uIcc 0 d ⊆ I) (hz : z ∈ W) :
    HasFDerivAt (primitive F d) (∫ t in (0:ℝ)..d, fderiv ℂ (F t) z) z := by
  apply hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℂ) (f := fun x s => F s x)
    (h.space.mem_nhds hz)
  · exact fun _ hp => ((h.joint _ (hd hp.2) _ hp.1).comp (f := Prod.swap)
      continuous_swap.continuousAt).continuousWithinAt
  · exact fun t ht x hx => (h.hol t (hd ht) x hx).differentiableAt.differentiableWithinAt
  · exact fun _ hp => ((h.spatial (hd hp.2) hp.1).comp (f := Prod.swap)
      continuous_swap.continuousAt).continuousWithinAt

theorem hol_primitive (hd : uIcc 0 d ⊆ I) (hz : z ∈ W) :
    AnalyticAt ℂ (primitive F d) z :=
  (show DifferentiableOn ℂ (primitive F d) W from
    fun _ hw => (h.primitive_deriv hd hw).differentiableAt.differentiableWithinAt)
    |>.analyticAt_of_finiteDimensional (h.space.mem_nhds hz)

theorem regular_primitive (hz : z ∈ W) : ∃ d, uIcc 0 d ⊆ I ∧
    (fderiv ℂ (primitive F d) z).IsInvertible := by
  have hm := ContinuousAt.stronglyMeasurableAtFilter (μ := volume) h.time (h.spatial_curve hz) 0 h.zero
  have ht := (integral_hasDerivAt_right (a := 0) IntervalIntegrable.refl hm
    (h.spatial_curve hz 0 h.zero)).tendsto_slope_zero
  simp only [zero_add,integral_same,sub_zero,h.initial hz] at ht
  have hh := ((analytic_det _).continuousAt.tendsto.comp ht).eventually
    (isOpen_ne_fun continuous_id continuous_const |>.eventually_mem
      (show (ContinuousLinearMap.id ℂ CPhase).det ≠ 0 by rw [det_id]; exact one_ne_zero))
  obtain ⟨a,b,h₀,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.time.mem_nhds h.zero)
  obtain ⟨d,hdet,hd⟩ := (hh.and ((isOpen_Ioo.eventually_mem h₀).filter_mono nhdsWithin_le_nhds)).exists
  have hsub := (OrdConnected.uIcc_subset (s := Ioo a b) inferInstance h₀ hd).trans hi
  have hdi : ((d⁻¹) • (∫ t in (0:ℝ)..d, fderiv ℂ (F t) z)).IsInvertible :=
    (regular_iff _).mpr hdet
  refine ⟨d,hsub,?_⟩
  rw [(h.primitive_deriv hsub hz).fderiv]
  apply Geometry.invertible
  intro v hv
  apply hdi.injective
  rw [map_zero]
  change d⁻¹ • (∫ t in (0:ℝ)..d, fderiv ℂ (F t) z) v = 0
  rw [hv,smul_zero]

theorem flow_deriv (hd : uIcc 0 d ⊆ I) (hz : z ∈ W) :
    HasDerivAt (fun t : ℝ => primitive F d (F t z)) (F d z - z) 0 := by
  let g := fun t => F t z
  have hc : ∀ t ∈ I, ContinuousAt g t := fun _ ht => h.curve ht hz
  have hi : IntervalIntegrable g volume 0 d :=
    (show ContinuousOn g (uIcc 0 d) from fun _ ht => (hc _ (hd ht)).continuousWithinAt).intervalIntegrable
  have hm := ContinuousAt.stronglyMeasurableAtFilter (μ := volume) h.time hc
  have hd' := hd right_mem_uIcc
  have ht := integral_hasFDerivAt_of_tendsto_ae hi (hm _ h.zero) (hm _ hd')
    ((hc _ h.zero).tendsto.mono_left inf_le_left) ((hc _ hd').tendsto.mono_left inf_le_left)
  have ht' : HasDerivAt (fun t : ℝ => (0+t,d+t)) (1,1) 0 :=
    ((hasDerivAt_id' _).const_add _).prodMk ((hasDerivAt_id' _).const_add _)
  have ha : HasFDerivAt (fun p : ℝ × ℝ => ∫ x in p.1..p.2, g x)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (g d) -
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (g 0)) (0+0,d+0) := by
    simpa only [add_zero] using ht
  have hb := ha.comp_hasDerivAt 0 ht'
  have hh : HasDerivAt (fun t : ℝ => ∫ x in 0+t..d+t, g x) (F d z - z) 0 := by
    simpa [Function.comp_def,g,h.identity _ hz] using hb
  apply hh.congr_of_eventuallyEq
  filter_upwards [h.time.eventually_mem h.zero] with t ht
  rw [primitive,← integral_comp_add_right g t]
  simp only [h.add _ ht _ hz,g]

end LocalFlow
end K3HermanRings.Rotation
end
