module

public import K3HermanRings.Numerals
public import K3HermanRings.Volume.Integral
public import TauCeti.Analysis.Complex.Wirtinger.LeviForm
public import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic

/-!
# Compactly supported integration by parts in two complex variables

We use the divergence-free field (∂₁g, −∂₀g) for a holomorphic
function g. All integrations take place in one coordinate patch.
-/

@[expose] public noncomputable section

open scoped K3HermanRings.Numerals

namespace K3HermanRings.Calculus

open Set MeasureTheory Filter Complex ComplexConjugate TauCeti Model
open scoped Topology ContDiff

abbrev Scalar := CPhase → ℂ
abbrev Potential := CPhase → ℝ
abbrev e (i : Digit) : CPhase := basis i

variable {U K : Set CPhase} {x : CPhase} {f g : Scalar}

theorem compact_field (hK : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) (hz : ∀ x ∈ U \ K, f x = 0) (v : CPhase) :
    IntegrableOn (fun x => conjWirtingerDeriv f x v) K ∧
      ∫ x in K, conjWirtingerDeriv f x v = 0 := by
  let F := K.indicator f
  have he (x) (hx : x ∈ K) : F =ᶠ[𝓝 x] f := by
    filter_upwards [ho.eventually_mem (hs hx)] with y hy
    by_cases h : y ∈ K
    · exact indicator_of_mem h _
    · exact (indicator_of_notMem h _).trans (hz y ⟨hy,h⟩).symm
  have he' (x) (hx : x ∉ K) : F =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hK.isClosed.isOpen_compl.eventually_mem hx] with y hy
    exact indicator_of_notMem hy _
  have hF : ContDiff ℝ 1 F := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ K
    · exact (hf x hx).congr_of_eventuallyEq (he x hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (he' x hx)
  have hc : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact hK support_indicator_subset
  have hi (w) := integrable_fderiv_apply_of_hasCompactSupport (μ := volume) hF hc w
  have hr : K.indicator (fun x => conjWirtingerDeriv f x v) =
      fun x => conjWirtingerDeriv F x v := by
    funext x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx,(he x hx).conjWirtingerDeriv_eq]
    · rw [indicator_of_notMem hx,(he' x hx).conjWirtingerDeriv_eq]
      simp
  rw [← integrable_indicator_iff hK.measurableSet,← integral_indicator hK.measurableSet,hr]
  simp only [conjWirtingerDeriv_apply]
  refine ⟨((hi v).add ((hi (I • v)).smul I)).smul ((2:ℂ)⁻¹),?_⟩
  have hi' : Integrable (fun x => I • (fderiv ℝ F x) (I • v)) volume := (hi _).smul I
  rw [integral_smul,integral_add (hi v) hi',integral_smul,
    integral_fderiv_apply_eq_zero_of_hasCompactSupport hF hc,
    integral_fderiv_apply_eq_zero_of_hasCompactSupport hF hc]
  simp

def d (g : Scalar) (i : Digit) (x : CPhase) := fderiv ℂ g x (e i)
def ham (g : Scalar) (x : CPhase) := d g 1 x • e 0 - d g 0 x • e 1

theorem cd_d (hg : AnalyticAt ℂ g x) (i : Digit) {n : WithTop ℕ∞} :
    ContDiffAt ℂ n (d g i) x := hg.fderiv.contDiffAt.clm_apply contDiffAt_const

theorem cd_ham (hg : AnalyticAt ℂ g x) {n : WithTop ℕ∞} :
    ContDiffAt ℂ n (ham g) x :=
  ((cd_d hg 1).smul contDiffAt_const).sub ((cd_d hg 0).smul contDiffAt_const)

theorem ham_ker (g : Scalar) (x : CPhase) : fderiv ℂ g x (ham g x) = 0 := by
  simp [ham,d,mul_comm]

theorem mixed (hg : AnalyticAt ℂ g x) :
    fderiv ℂ (d g 1) x (e 0) = fderiv ℂ (d g 0) x (e 1) := by
  have h (i j) : fderiv ℂ (d g i) x (e j) = fderiv ℂ (fderiv ℂ g) x (e j) (e i) := by
    unfold d
    rw [fderiv_clm_apply hg.fderiv.differentiableAt (differentiableAt_const _)]
    simp
  rw [h,h]
  exact (hg.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp) _ _

theorem stokes (hK : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U)
    (hg : ∀ x ∈ K, AnalyticAt ℂ g x) (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x)
    (hz : ∀ x ∈ U \ K, f x = 0) :
    ∫ x in K, conjWirtingerDeriv f x (ham g x) = 0 := by
  let F (i : Digit) (x : CPhase) := conj (d g i x) * f x
  have hi (i j) := compact_field (f := F i) hK ho hs (fun x hx =>
    (conjCLE.contDiff.contDiffAt.comp x ((cd_d (hg x hx) i).restrict_scalars ℝ)).mul (hf x hx))
      (fun x hx => by simp [F,hz x hx]) (e j)
  have he (x) (hx : x ∈ K) (i j) :
      conjWirtingerDeriv (F i) x (e j) = conj (d g i x) * conjWirtingerDeriv f x (e j) +
        f x * conj (fderiv ℂ (d g i) x (e j)) := by
    have hd := (cd_d (n := 1) (hg x hx) i).differentiableAt one_ne_zero
    unfold F
    rw [conjWirtingerDeriv_fun_mul (f := fun y => conj (d g i y)) ((hd.restrictScalars ℝ).star)
      ((hf x hx).differentiableAt one_ne_zero)]
    simp [conjWirtingerDeriv_conj_comp_apply,hd.wirtingerDeriv_eq_fderiv]
  have hh : EqOn (fun x => conjWirtingerDeriv f x (ham g x)) (fun x =>
      conjWirtingerDeriv (F 1) x (e 0) - conjWirtingerDeriv (F 0) x (e 1)) K := by
    intro x hx
    dsimp only
    rw [he x hx,he x hx,mixed (hg _ hx)]
    simp [ham]
  rw [setIntegral_congr_fun hK.measurableSet hh,integral_sub (hi 1 0).1 (hi 0 1).1,
    (hi 1 0).2,(hi 0 1).2,sub_zero]

end K3HermanRings.Calculus
end
