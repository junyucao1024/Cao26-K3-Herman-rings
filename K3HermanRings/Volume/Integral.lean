module

public import K3HermanRings.Volume.Canonical
import Mathlib.Tactic

/-! # Integrals in an arbitrary surface chart -/

@[expose] public noncomputable section

namespace K3HermanRings.Volume

open Filter Set MeasureTheory Projective Residue Penteract Geometry
open scoped Topology ENNReal

variable {s : Param} {U S : Set CPhase} {j : CPhase → Surface s}
  (h : Good s)

theorem restrict_image (hj : Chart U j) (hm : MeasurableSet S) (hs : S ⊆ U) :
    (area h).restrict (j '' S) = localMeasure S j := by
  ext E he
  have hc := hj.continuousOn.mono hs
  rw [Measure.restrict_apply he,← image_preimage_inter,
    mass_image h hj (continuous_preimage hc hm he) (inter_subset_right.trans hs),
    localMeasure,Measure.map_apply_of_aemeasurable (hc.aemeasurable hm) he,
    Measure.restrict_apply' hm,withDensity_apply _ (continuous_preimage hc hm he)]

theorem image_integral {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hj : Chart U j) (hm : MeasurableSet S) (hs : S ⊆ U)
    {F : Surface s → X} (hF : AEStronglyMeasurable F ((area h).restrict (j '' S))) :
    ∫ p in j '' S, F p ∂area h = ∫ u in S, ‖omega j u‖^2 • F (j u) := by
  have hc := hj.continuousOn.mono hs
  have hw : AEMeasurable (weight j) (volume.restrict S) :=
    (((sq_cont h hj).mono hs).aemeasurable hm).ennreal_ofReal
  rw [restrict_image h hj hm hs,localMeasure] at hF ⊢
  rw [integral_map (hc.aemeasurable hm) hF,
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hw
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ hm]
  simp [weight]

theorem image_integral_real (hj : Chart U j) (hm : MeasurableSet S) (hs : S ⊆ U)
    {F : Surface s → ℝ} (hF : ContinuousOn F (j '' S)) :
    ∫ p in j '' S, F p ∂area h = ∫ u in S, ‖omega j u‖^2 * F (j u) :=
  image_integral h hj hm hs (hF.aestronglyMeasurable (hj.meas_image hm hs))

theorem image_lintegral (hj : Chart U j) (hm : MeasurableSet S) (hs : S ⊆ U)
    {F : Surface s → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p in j '' S, F p ∂area h = ∫⁻ u in S, weight j u * F (j u) := by
  have hc := hj.continuousOn.mono hs
  rw [restrict_image h hj hm hs,localMeasure,
    lintegral_map' hF.aemeasurable (hc.aemeasurable hm),restrict_withDensity hm]
  exact lintegral_withDensity_eq_lintegral_mul₀
    (((sq_cont h hj).mono hs).aemeasurable hm).ennreal_ofReal
    (hF.comp_aemeasurable (hc.aemeasurable hm))

end K3HermanRings.Volume
end
