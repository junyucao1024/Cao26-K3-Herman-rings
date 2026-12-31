module

public import K3HermanRings.Monotonicity.Alternating
import Mathlib.Tactic

/-! # Squared radius on a holomorphic graph -/

@[expose] public noncomputable section

namespace K3HermanRings.Monotonicity

open Complex ComplexConjugate Calculus TauCeti
open scoped Topology ContDiff

variable {ι : Type} [Fintype ι] {f : ι → Scalar} {x : CPhase}

def radius (f : ι → Scalar) (x : CPhase) := ∑ i, ‖f i x‖^2
def weight (f : ι → Scalar) (x : CPhase) := ∑ j, ∑ i, ‖jac (f i) (f j) x‖^2
def radial (f : ι → Scalar) (x : CPhase) := ∑ j, ‖along (radius f) (f j) x‖^2

theorem radius_nn (f : ι → Scalar) (x) : 0 ≤ radius f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem weight_nn (f : ι → Scalar) (x) : 0 ≤ weight f x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem radius_le (f : ι → Scalar) (x i) : ‖f i x‖^2 ≤ radius f x :=
  Finset.single_le_sum (f := fun a => ‖f a x‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem weight_le (f : ι → Scalar) (x i j) : ‖jac (f i) (f j) x‖^2 ≤ weight f x := by
  apply le_trans (b := ∑ k, ‖jac (f k) (f j) x‖^2)
  · exact Finset.single_le_sum (f := fun a => ‖jac (f a) (f j) x‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  · exact Finset.single_le_sum (f := fun b => ∑ k, ‖jac (f k) (f b) x‖^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem diff_radius (hf : ∀ i, AnalyticAt ℂ (f i) x) :
    ContDiffAt ℝ 2 (radius f) x :=
  ContDiffAt.sum fun i _ => ((hf i).contDiffAt.restrict_scalars ℝ).norm_sq ℝ

theorem cont_weight (hf : ∀ i, AnalyticAt ℂ (f i) x) :
    ContinuousAt (weight f) x :=
  tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun i _ =>
    ((hf i).fderiv.continuousAt.clm_apply
      (cd_ham (n := 1) (hf j)).continuousAt).norm.pow 2

theorem leaf_radius (hf : ∀ i, AnalyticAt ℂ (f i) x) (g : Scalar) :
    leaf (radius f) g x = ∑ i, ‖jac (f i) g x‖^2 := by
  have he : radius f = ∑ i, (fun y => ‖f i y‖^2) := by ext; simp [radius]
  rw [leaf,lap,he,leviForm_sum _ (fun i _ =>
    ((hf i).contDiffAt.restrict_scalars ℝ).norm_sq ℝ)]
  simp only [LinearMap.sum_apply,re_sum]
  exact Finset.sum_congr rfl fun i _ => lap_sq (hf i) _

theorem along_radius (hf : ∀ i, AnalyticAt ℂ (f i) x) (g : Scalar) :
    along (radius f) g x = ∑ i, conj (f i x) * jac (f i) g x := by
  let a i (y : CPhase) := f i y * conj (f i y)
  have he : (fun y => (radius f y : ℂ)) = fun y => ∑ i, a i y := by
    ext1 y
    simp [radius,a,Complex.mul_conj']
  have hd i := (hf i).differentiableAt.restrictScalars ℝ
  have hs (b : ι → CPhase →L⋆[ℂ] ℂ) (v : CPhase) (s : Finset ι) :
      (∑ i ∈ s, b i) v = ∑ i ∈ s, b i v := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp [hi,ih]
  apply (starRingEnd ℂ).injective
  rw [along,dz,← conjWirtingerDeriv_ofReal_comp_apply,he,
    conjWirtingerDeriv_fun_sum (g := a) (fun i _ => (hd i).mul (hd i).star),hs,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold a
  rw [conjWirtingerDeriv_fun_mul (g := fun y => conj (f i y)) (hd i) (hd i).star,
    (hf i).differentiableAt.conjWirtingerDeriv_eq_zero]
  simp [conjWirtingerDeriv_conj_comp_apply,(hf i).differentiableAt.wirtingerDeriv_eq_fderiv,jac]

theorem radial_le (hf : ∀ i, AnalyticAt ℂ (f i) x) :
    2 * radial f x ≤ radius f x * weight f x := by
  simp only [radial,along_radius hf]
  exact alternating (fun i => f i x) (fun i j => jac (f i) (f j) x) fun _ _ => jac_swap _ _ _

end K3HermanRings.Monotonicity
end
