module

public import K3HermanRings.Monotonicity.Maximum
import Mathlib.Tactic

/-! # Inner volume measured by one projection -/

@[expose] public noncomputable section

namespace K3HermanRings.Monotonicity

open Set Filter Calculus Intersection Volume MeasureTheory Metric
open scoped Topology

variable {ι : Type} [Fintype ι] {f : ι → Scalar} {x : CPhase}
  {U K : Set CPhase} {R : ℝ}

def unitVolume := volume.real (ball (0 : CPhase) 1)

theorem unit_pos : 0 < unitVolume :=
  ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' (measure_ball_lt_top.ne)

theorem ball_volume {t : ℝ} (ht : 0 < t) :
    volume.real (closedBall (0 : CPhase) t) = t^4 * unitVolume := by
  have hr : Module.finrank ℝ CPhase = 4 := by
    simp [CPhase,Module.finrank_pi_fintype,Complex.finrank_real_complex]
  rw [Measure.addHaar_real_closedBall volume _ ht.le,hr]
  rfl

theorem projection_volume {S : Set CPhase} (hm : MeasurableSet S)
    {u v : Scalar} (hu : AnalyticOnNhd ℂ u S) (hv : AnalyticOnNhd ℂ v S)
    (hi : InjOn (packed u v) S) :
    ∫ z in S, ‖jac u v z‖^2 = volume.real (packed u v '' S) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume hm
    (fun z hz => (((packed_deriv (hu z hz) (hv z hz)).differentiableAt.hasFDerivAt).restrictScalars
      ℝ).hasFDerivWithinAt) hi (fun _ => (1:ℝ))
  rw [setIntegral_const,smul_eq_mul,mul_one] at h
  rw [h]
  apply setIntegral_congr_fun hm
  intro z hz
  dsimp only
  rw [real_det,jac_det (hu z hz) (hv z hz),abs_of_nonneg (sq_nonneg _),smul_eq_mul,mul_one]

def scale (ι : Type) [Fintype ι] (t : ℝ) := 9 * (Fintype.card ι : ℝ) * t^2

theorem scale_small (ι : Type) [Fintype ι] {R : ℝ} (hr : 0 < R) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 2 * scale ι t ≤ R := by
  have h : Continuous (fun t => 2 * scale ι t) := by unfold scale; fun_prop
  have he : 2 * scale ι 0 < R := by simpa [scale] using hr
  exact ((h.continuousAt.eventually (eventually_lt_nhds he)).mono fun _ a =>
    (le_of_lt a)).filter_mono nhdsWithin_le_nhds

theorem radius_bound {t : ℝ} (h : ∀ i, ‖f i x‖ ≤ 3 * t) :
    radius f x ≤ scale ι t := by
  have hh := Finset.sum_le_card_nsmul Finset.univ (fun i => ‖f i x‖^2) ((3*t)^2)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
  rw [nsmul_eq_mul,Finset.card_univ] at hh
  exact hh.trans_eq (by unfold scale; ring)

theorem Patch.inner (p : Patch f U K R) (hx : x ∈ U)
    (hz : ∀ i, f i x = 0) {a b : ι} (hm : Maximal f x a b) :
    ∃ (t : ℝ) (S : Set CPhase), 0 < t ∧ 2 * scale ι t ≤ R ∧ IsCompact S ∧ S ⊆ K ∧
       (∀ y ∈ S, radius f y ≤ scale ι t) ∧
        ∫ y in S, ‖jac (f a) (f b) y‖^2 = t^4 * unitVolume := by
  have hxK : x ∈ K := (p.region x).mpr ⟨hx,by simpa [radius,hz] using p.pos.le⟩
  obtain ⟨g,hg,hgx,hfg,hb⟩ := hm.inverse (p.analytic x hxK) hz
  have hu : ∀ᶠ y in 𝓝 0, g y ∈ U := hg.continuousAt.eventually
    (p.domain.eventually_mem (by rw [hgx]; exact hx))
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (show ∀ᶠ y in 𝓝 0, g y ∈ U ∧ AnalyticAt ℂ g y ∧ packed (f a) (f b) (g y) = y ∧
      ∀ i, ‖f i (g y)‖ ≤ 3 * ‖y‖ from hu.and (hg.eventually_analyticAt.and (hfg.and hb)))
  obtain ⟨t,ht,htr,hR⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (((eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds).and (scale_small ι p.pos))).exists
  let S := g '' closedBall 0 t
  have hh := fun {y} (hy : y ∈ closedBall (0:CPhase) t) => hs (closedBall_subset_closedBall htr.le hy)
  have hc : IsCompact S := (isCompact_closedBall _ _).image_of_continuousOn
    (fun _ hy => (hh hy).2.1.continuousAt.continuousWithinAt)
  have hl (y) (hy : y ∈ S) : radius f y ≤ scale ι t := by
    obtain ⟨z,hz',rfl⟩ := hy
    have hv : ‖z‖ ≤ t := by simpa using hz'
    exact radius_bound fun i => ((hh hz').2.2.2 i).trans (by gcongr)
  have hsub : S ⊆ K := by
    rintro _ ⟨z,hz',rfl⟩
    exact (p.region _).mpr ⟨(hh hz').1,(hl _ (mem_image_of_mem g hz')).trans (by linarith [p.pos])⟩
  refine ⟨t,S,ht,hR,hc,hsub,hl,?_⟩
  have hi : InjOn (packed (f a) (f b)) S := by
    rintro _ ⟨z,hz',rfl⟩ _ ⟨w,hw,rfl⟩ he
    rw [(hh hz').2.2.1,(hh hw).2.2.1] at he
    rw [he]
  have him : packed (f a) (f b) '' S = closedBall 0 t := by
    unfold S
    rw [image_image]
    exact image_congr (g := id) (fun _ hy => (hh hy).2.2.1) |>.trans (image_id _)
  rw [projection_volume hc.measurableSet (fun y hy => p.analytic y (hsub hy) a)
    (fun y hy => p.analytic y (hsub hy) b) hi,him,ball_volume ht]

end K3HermanRings.Monotonicity
end
