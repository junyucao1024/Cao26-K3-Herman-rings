module

public import K3HermanRings.Geometry.Inverse
public import K3HermanRings.Dynamics.Volume
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.RingTheory.Complex
import Mathlib.Tactic

/-!
# The Jacobian of changes of holomorphic coordinates

All coordinate volumes use the standard Lebesgue measure on the two
complex variables. A fixed convention factor disappears on normalization.
-/

@[expose] public noncomputable section

namespace K3HermanRings

open Filter Set MeasureTheory Projective Residue Penteract
open scoped Topology ENNReal

variable {s : Param} {U V S : Set CPhase} {j k : CPhase → Surface s}
  {E : Set (Surface s)}

theorem real_det (f : CPhase →L[ℂ] CPhase) : (f.restrictScalars ℝ).det = ‖f.det‖^2 := by
  simp [ContinuousLinearMap.det,LinearMap.det_restrictScalars,Algebra.norm_complex_apply,
    Complex.normSq_eq_norm_sq]

theorem continuous_preimage {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {W : Set X}
    {f : X → Y} {B : Set Y} (hf : ContinuousOn f W) (hw : MeasurableSet W)
    (hb : MeasurableSet B) : MeasurableSet (f ⁻¹' B ∩ W) := by
  have he : Subtype.val '' (W.domRestrict f ⁻¹' B) = f ⁻¹' B ∩ W := by
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact ⟨hy,y.property⟩,fun h => ⟨⟨_,h.2⟩,h.1,rfl⟩⟩
  exact he ▸ hw.subtype_image (hf.domRestrict.measurable hb)

theorem Projective.Chart.continuousOn (hj : Chart U j) : ContinuousOn j U :=
  fun _ hu => (hj.analytic _ hu).cont.continuousWithinAt

theorem Projective.Chart.meas_image (hj : Chart U j) (hS : MeasurableSet S)
    (hs : S ⊆ U) : MeasurableSet (j '' S) :=
  hS.image_of_continuousOn_injOn (hj.continuousOn.mono hs) (hj.inj.mono hs)

theorem Projective.Chart.meas_source (hj : Chart U j) (he : MeasurableSet E) :
    MeasurableSet (j ⁻¹' E ∩ U) := continuous_preimage hj.continuousOn hj.domain.measurableSet he

namespace Volume

def weight (j : CPhase → Surface s) (u : CPhase) := ENNReal.ofReal (‖omega j u‖^2)

def localMeasure (U : Set CPhase) (j : CPhase → Surface s) :=
  Measure.map j ((volume.withDensity (weight j)).restrict U)

theorem local_apply (hj : Chart U j) (hE : MeasurableSet E) :
    localMeasure U j E = ∫⁻ u in j ⁻¹' E ∩ U, weight j u := by
  rw [localMeasure,Measure.map_apply_of_aemeasurable
    (hj.continuousOn.aemeasurable hj.domain.measurableSet) hE,
    Measure.restrict_apply' hj.domain.measurableSet,withDensity_apply _ (hj.meas_source hE)]

theorem local_image (hj : Chart U j) (hS : MeasurableSet S) (hs : S ⊆ U) :
    localMeasure U j (j '' S) = ∫⁻ u in S, weight j u := by
  rw [local_apply hj (hj.meas_image hS hs),hj.inj.preimage_image_inter hs]

theorem change (h : Good s) (hj : Chart U j) (hk : Chart V k)
    (hS : MeasurableSet S) (hs : S ⊆ U) (hi : j '' S ⊆ k '' V) :
    localMeasure V k (j '' S) = localMeasure U j (j '' S) := by
  let g := coord V k ∘ j
  have hp (u) (hu : u ∈ S) : j u ∈ k '' V := hi (mem_image_of_mem _ hu)
  have hg (u) (hu : u ∈ S) : AnalyticAt ℂ g u :=
    (hk.coord_reads (hp u hu)).hol (hj.analytic u (hs hu))
  have he (u) (hu : u ∈ S) : k (g u) = j u := coord_spec (hp u hu)
  have he' : g '' S = k ⁻¹' (j '' S) ∩ V := by
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,hu,(he u hu).symm⟩,coord_mem (hp u hu)⟩
    · rintro ⟨⟨u,hu,he'⟩,hv⟩
      exact ⟨u,hu,by rw [show g u = coord V k (j u) from rfl,he',hk.coord_apply hv]⟩
  have hi' : InjOn g S := fun u hu v hv e => hj.inj (hs hu) (hs hv)
    ((he _ hu).symm.trans ((congrArg k e).trans (he _ hv)))
  rw [local_apply hk (hj.meas_image hS hs),← he',local_image hj hS hs,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
      (fun u hu => ((hg _ hu).differentiableAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
      hi']
  apply setLIntegral_congr_fun hS
  intro u hu
  have hh : j =ᶠ[𝓝 u] k ∘ g :=
    (((hj.analytic _ (hs hu)).cont.tendsto.eventually
      (hk.open_image.eventually_mem (hp u hu))).mono fun _ hv => (coord_spec hv).symm)
  have hw := pullback h (hk.analytic _ (coord_mem (hp u hu))) (hj.analytic _ (hs hu))
    (hg u hu) rfl hh
  simp only [weight,hw,norm_mul,mul_pow,real_det,abs_of_nonneg (sq_nonneg (_ : ℝ)),
    ENNReal.ofReal_mul (sq_nonneg _)]
  exact mul_comm _ _

end Volume
end K3HermanRings
end
