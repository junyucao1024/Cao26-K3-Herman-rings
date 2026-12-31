module

public import K3HermanRings.Monotonicity.Radius
public import K3HermanRings.Monotonicity.Cutoff
import Mathlib.Tactic

/-! # The weighted radial inequality from integration by parts -/

@[expose] public noncomputable section

namespace K3HermanRings.Monotonicity

open Set Complex ComplexConjugate Calculus TauCeti MeasureTheory
open scoped Topology ContDiff

variable {ι : Type} [Fintype ι] {f : ι → Scalar} {x : CPhase}
  {U K : Set CPhase} {R b : ℝ}

structure Patch (f : ι → Scalar) (U K : Set CPhase) (R : ℝ) : Prop where
  pos : 0 < R
  domain : IsOpen U
  compact : IsCompact K
  region : ∀ y, y ∈ K ↔ y ∈ U ∧ radius f y ≤ R
  analytic : ∀ y ∈ K, ∀ i, AnalyticAt ℂ (f i) y

theorem differentiate {ϕ : ℝ → ℝ} {F : Potential} {a : ℝ}
    (hd : HasDerivAt ϕ a (F x)) (hf : DifferentiableAt ℝ F x) (v : CPhase) :
    conjWirtingerDeriv (fun y => (ϕ (F y) : ℂ)) x v = a * conj (dz F x v) := by
  have hx := ofRealCLM.hasFDerivAt.comp x (hd.comp_hasFDerivAt x hf.hasFDerivAt)
  have hy := ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt
  rw [dz,← conjWirtingerDeriv_ofReal_comp_apply,conjWirtingerDeriv_apply,
    conjWirtingerDeriv_apply]
  change (2:ℂ)⁻¹ • (fderiv ℝ (ofRealCLM ∘ ϕ ∘ F) x v +
    I • fderiv ℝ (ofRealCLM ∘ ϕ ∘ F) x (I • v)) =
    (a:ℂ) * ((2:ℂ)⁻¹ • (fderiv ℝ (ofRealCLM ∘ F) x v +
      I • fderiv ℝ (ofRealCLM ∘ F) x (I • v)))
  rw [hx.fderiv,hy.fderiv]
  simp
  ring

namespace Patch

variable (p : Patch f U K R)
include p

theorem subset : K ⊆ U := fun y hy => ((p.region y).mp hy).1
theorem bound (hx : x ∈ K) : radius f x ≤ R := ((p.region x).mp hx).2

theorem radial_identity (hb : 0 < b) (j : ι) :
    ∫ x in K, cutoff R b (radius f x) * (∑ i, ‖jac (f i) (f j) x‖^2) +
      rate R b (radius f x) * ‖along (radius f) (f j) x‖^2 = 0 := by
  let g x : ℂ := cutoff R b (radius f x)
  have hd (x) (hx : x ∈ K) := diff_radius (p.analytic x hx)
  have hg (x) (hx : x ∈ K) : ContDiffAt ℝ 1 g x :=
    ofRealCLM.contDiff.contDiffAt.comp x ((cutoff_smooth R hb (radius_nn f x)).comp x
      ((hd x hx).of_le (by norm_num)))
  have hz (x) (hx : x ∈ U \ K) : g x * along (radius f) (f j) x = 0 := by
    have hlt : R < radius f x :=
      lt_of_not_ge fun he => hx.2 ((p.region x).mpr ⟨hx.1,he⟩)
    simp [g,cutoff_off b p.pos.le hlt.le]
  have hi := integrate_field p.compact p.domain p.subset (fun x hx => p.analytic x hx j) hd hg hz
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,ofReal_zero]
  refine Eq.trans ?_ hi
  apply setIntegral_congr_fun p.compact.measurableSet
  intro x hx
  dsimp only [g]
  rw [leaf_radius (p.analytic x hx),differentiate
    (cutoff_rate hb (radius_nn f x) (p.bound hx)) ((hd x hx).differentiableAt (by simp))]
  simp only [ofReal_add,ofReal_mul,ofReal_pow,← Complex.mul_conj',along]
  ring

theorem regular (hb : 0 < b) (hx : x ∈ K) :
    ContinuousAt (fun y => rate R b (radius f y)) x ∧
    ContinuousAt (fun y => kernel R b (radius f y)) x := by
  have hc := (diff_radius (p.analytic x hx)).continuousAt
  have hu : radius f x + b ≠ 0 := (add_pos_of_nonneg_of_pos (radius_nn _ _) hb).ne'
  unfold rate kernel
  constructor <;> fun_prop (disch := positivity)

theorem weighted (hb : 0 < b) :
    ∫ x in K, kernel R b (radius f x) * weight f x ≤ 2 * R^2 * ∫ x in K, weight f x := by
  let A j x := cutoff R b (radius f x) * (∑ i, ‖jac (f i) (f j) x‖^2) +
    rate R b (radius f x) * ‖along (radius f) (f j) x‖^2
  have hi (j) : IntegrableOn (A j) K := by
    apply ContinuousOn.integrableOn_compact p.compact
    intro x hx
    have ha := p.analytic x hx
    have hd := diff_radius ha
    exact ((((cutoff_smooth _ hb (radius_nn _ _)).continuousAt.comp hd.continuousAt).mul
        (tendsto_finsetSum _ fun i _ =>
          ((ha i).fderiv.continuousAt.clm_apply (cd_ham (n := 1) (ha j)).continuousAt).norm.pow 2)).add
      ((p.regular hb hx).1.mul ((cd_along hd (ha j)).continuousAt.norm.pow 2))).continuousWithinAt
  have hz : ∫ x in K, ∑ j, A j x = 0 := by
    rw [integral_finsetSum _ (fun j _ => hi j)]
    exact Finset.sum_eq_zero fun j _ => p.radial_identity hb j
  have hw : IntegrableOn (weight f) K :=
    ContinuousOn.integrableOn_compact p.compact fun x hx =>
      (cont_weight (p.analytic x hx)).continuousWithinAt
  have hk : IntegrableOn (fun x => kernel R b (radius f x) * weight f x) K :=
    ContinuousOn.integrableOn_compact p.compact fun x hx =>
      ((p.regular hb hx).2.mul (cont_weight (p.analytic x hx))).continuousWithinAt
  rw [← integral_const_mul,← sub_nonpos,← integral_sub hk (hw.const_mul _),← hz]
  apply setIntegral_mono_on (hk.sub (hw.const_mul _))
    (integrable_finsetSum _ (fun i _ => hi i)) p.compact.measurableSet
  intro x hx
  simp only [Pi.sub_apply,A,Finset.sum_add_distrib,← Finset.mul_sum,← sub_mul]
  change _ ≤ cutoff R b _ * weight f x + rate R b _ * radial f x
  apply le_trans (mul_le_mul_of_nonneg_right (cutoff_error hb (radius_nn _ _) (p.bound hx))
    (weight_nn _ _))
  rw [add_mul,mul_assoc]
  apply add_le_add_right
  apply mul_le_mul_of_nonpos_left _ (rate_nonpos hb (radius_nn _ _) (p.bound hx))
  linarith [radial_le (p.analytic x hx)]

end Patch
end K3HermanRings.Monotonicity
end
