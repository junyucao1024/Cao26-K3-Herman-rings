module

public import K3HermanRings.Rotation.Contraction
import Mathlib.Tactic

/-!
# The angular fields on a biannulus

Our time coordinate is in turns. The i-th generator is therefore
2πi times the i-th logarithmic coordinate vector. These fields span
the complex tangent space at every point of the biannulus.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Rotation

open Set Filter Projective Model Residue
open scoped Topology Real

def speed (z : CPhase) (i : Digit) := 2 * (π:ℂ) * Complex.I * z i
def angular (z : CPhase) (i : Digit) : Vec := speed z i • basis i

theorem spin_deriv (z : CPhase) (i : Digit) :
    HasDerivAt (fun t => spin (time (basis i) t) z) (angular z i) 0 := by
  rw [hasDerivAt_pi]
  intro j
  simp only [time,spin_radians,radians,Pi.smul_apply,smul_eq_mul,basis_apply]
  by_cases hij : j = i
  · subst j
    have ht := (((((hasDerivAt_id' (0:ℝ)).ofReal_comp).const_mul (2 * (π:ℂ))).mul_const
      Complex.I).cexp.mul_const (z i))
    simpa [angular,speed] using ht
  · simp [hij,angular]
    exact hasDerivAt_const _ _

theorem back_deriv (z : CPhase) (i : Digit) :
    HasDerivAt (fun t => spin (-time (basis i) t) z) (-angular z i) 0 := by
  have he : (fun t => spin (-time (basis i) t) z) =
      (fun t => spin (time (basis i) t) z) ∘ (fun t => -t) := by
    funext t
    simp [time]
  rw [he]
  have ha : HasDerivAt (fun t => spin (time (basis i) t) z) (angular z i) (-(0:ℝ)) := by
    rw [neg_zero]; exact spin_deriv _ _
  simpa using! ha.scomp 0 (h := fun t : ℝ => -t) (hasDerivAt_id' _).neg

theorem angular_det (z : CPhase) :
    det (angular z 0) (angular z 1) = speed z 0 * speed z 1 := by
  simp [angular,det]

theorem speed_ne {z : CPhase} (hz : Nonvanishing z) (i : Digit) : speed z i ≠ 0 :=
  mul_ne_zero turn_const_ne (hz i)

theorem angular_ne {z : CPhase} (hz : Nonvanishing z) :
    det (angular z 0) (angular z 1) ≠ 0 := by
  rw [angular_det]
  exact mul_ne_zero (speed_ne hz _) (speed_ne hz _)

theorem spin_linear (a : TwoTorus) :
    spin a = ⇑(ContinuousLinearMap.mul ℂ CPhase (phaseExp a)) :=
  funext fun _ => mul_comm _ _

theorem spin_analytic (a : TwoTorus) (z : CPhase) : AnalyticAt ℂ (spin a) z := by
  rw [spin_linear]
  exact ContinuousLinearMap.analyticAt _ _

theorem spin_field (a : TwoTorus) (z : CPhase) (i : Digit) :
    angular (spin a z) i = fderiv ℂ (spin a) z (angular z i) := by
  rw [spin_linear,(ContinuousLinearMap.mul ℂ CPhase (phaseExp a)).fderiv]
  funext j
  by_cases hj : j = i
  · subst j; simp [angular,speed]; ring
  · simp [hj,angular]

theorem annuli_connected {r : ℝ} (hr : 0 < r) : IsPreconnected (annuli r) := by
  have hi : 0 < r/(2 * π) := by positivity
  have hh := annuli_image (r/(2 * π))
  rw [mul_div_cancel₀ _ (show 2 * π ≠ 0 by positivity)] at hh
  rw [← hh]
  exact (KAM.convex_complexStrip _ _).isPreconnected.image _ wind_cont.continuousOn

theorem invariant_constant {r : ℝ} (hr : 0 < r) {f : CPhase → ℂ}
    (hf : AnalyticOnNhd ℂ f (annuli r))
    (hinv : ∀ a, ∀ z ∈ annuli r, f (spin a z) = f z)
    {u : CPhase} (hu : u ∈ annuli r) : f u = f 1 := by
  apply (annuli_open r).is_const_of_fderiv_eq_zero (annuli_connected hr)
    hf.differentiableOn _ hu (one_mem hr)
  intro z hz
  have ha (i : Digit) : fderiv ℂ f z (angular z i) = 0 := by
    have hb : HasFDerivAt f (fderiv ℂ f z) (spin (time (basis i) 0) z) := by
      rw [time_zero,spin_zero]
      exact (hf z hz).differentiableAt.hasFDerivAt
    have hh := (hb.restrictScalars ℝ).comp_hasDerivAt 0 (spin_deriv z i)
    exact hh.unique ((hasDerivAt_const _ (f z)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => hinv _ z hz))
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨p,q,rfl⟩ := decompose (angular_ne (annuli_nonvanishing hz)) v
  simp [ha]

end K3HermanRings.Rotation
end
