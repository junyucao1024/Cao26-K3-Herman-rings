module

public import K3HermanRings.Calculus.Levi
public import TauCeti.Analysis.Complex.LogOneAddNormSq
import Mathlib.Tactic

/-!
# The affine Fubini–Study potential on a projective line

In our convention a line has area π. We keep the normalization factor
until the last step of the intersection calculation.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Calculus

open Set MeasureTheory Filter Complex ComplexConjugate TauCeti Projective
open scoped Topology ContDiff Laplacian

variable {f g : Scalar} {x : CPhase}

def fs (w : ℂ) := Real.log (1 + ‖w‖^2)
def density (w : ℂ) := ((1 + ‖w‖^2)^2)⁻¹
def jac (f g : Scalar) (x : CPhase) := fderiv ℂ f x (ham g x)
def cross (f g : Scalar) (x : CPhase) := density (f x) * density (g x) * ‖jac f g x‖^2

theorem density_pos (w : ℂ) : 0 < density w := by unfold density; positivity
theorem density_le (w : ℂ) : density w ≤ 1 := by
  apply inv_le_one_of_one_le₀
  exact one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _))

theorem cd_fs {n : WithTop ℕ∞} : ContDiff ℝ n fs :=
  (contDiff_const.add (contDiff_id.norm_sq ℝ)).log fun _ => by
    simp only [id_eq]; positivity

theorem cd_density {n : WithTop ℕ∞} : ContDiff ℝ n density :=
  ((contDiff_const.add (contDiff_id.norm_sq ℝ)).pow 2).inv fun _ => by
    simp only [id_eq]; positivity

theorem levi_plane (F : ℂ → ℝ) (z v : ℂ) :
    (leviForm F z v v).re = (Δ F z / 4) * ‖v‖^2 := by
  have he : leviForm F z v v = (‖v‖^2 : ℝ) * leviForm F z 1 1 := by
    have hv : v = v • (1 : ℂ) := (mul_one _).symm
    calc
      _ = leviForm F z (v • (1 : ℂ)) (v • (1 : ℂ)) := congrArg (fun w => leviForm F z w w) hv
      _ = _ := by
        rw [map_smul,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
        rw [mul_left_comm,← mul_assoc]
        simp [Complex.conj_mul']
  rw [he,InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply,mul_comm,-Complex.ofReal_pow]

theorem lap_comp (F : ℂ → ℝ) (hF : ContDiffAt ℝ 2 F (g x)) (hg : AnalyticAt ℂ g x)
    (v : CPhase) :
    lap (F ∘ g) x v = (Δ F (g x) / 4) * ‖fderiv ℂ g x v‖^2 := by
  rw [lap,leviForm_comp_apply hF hg.contDiffAt,levi_plane]

theorem lap_fs (hg : AnalyticAt ℂ g x) (v : CPhase) :
    lap (fs ∘ g) x v = density (g x) * ‖fderiv ℂ g x v‖^2 := by
  rw [lap_comp fs cd_fs.contDiffAt hg]
  have he : Δ fs (g x) = 4 * ‖deriv id (g x)‖^2 / (1 + ‖g x‖^2)^2 :=
    laplacian_log_one_add_norm_sq_of_analyticAt (f := id) analyticAt_id
  rw [he,deriv_id,norm_one]
  unfold density
  ring

theorem lap_sq (hg : AnalyticAt ℂ g x) (v : CPhase) :
    lap (fun y => ‖g y‖^2) x v = ‖fderiv ℂ g x v‖^2 := by
  have he : Δ (fun z : ℂ => ‖z‖^2) (g x) = 4 * ‖deriv id (g x)‖^2 :=
    laplacian_norm_sq_of_analyticAt (f := id) analyticAt_id
  change lap ((fun z : ℂ => ‖z‖^2) ∘ g) x v = _
  rw [lap_comp (fun z : ℂ => ‖z‖^2) (contDiffAt_id.norm_sq ℝ) hg,he]
  simp

theorem jac_eq (f g : Scalar) (x) : jac f g x = d f 0 x * d g 1 x - d f 1 x * d g 0 x := by
  simp [jac,d,ham,mul_comm]

theorem jac_swap (f g : Scalar) (x) : jac f g x = -jac g f x := by
  rw [jac_eq,jac_eq]
  ring

theorem cross_nonneg (f g : Scalar) (x) : 0 ≤ cross f g x :=
  mul_nonneg (mul_pos (density_pos _) (density_pos _)).le (sq_nonneg _)

theorem cross_symm (f g : Scalar) : cross f g = cross g f := by
  funext x
  rw [cross,cross,jac_swap,norm_neg,mul_comm (density (f x))]

theorem cross_self (f : Scalar) : cross f f = 0 := by
  funext x
  simp [cross,jac,ham_ker]

theorem cross_leaf (hf : AnalyticAt ℂ f x) (g : Scalar) :
    cross f g x = density (g x) * leaf (fs ∘ f) g x := by
  rw [cross,leaf,lap_fs hf,jac]
  ring

theorem cross_cont (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    ContinuousAt (cross f g) x :=
  ((cd_density (n := 1)).continuous.continuousAt.comp hf.continuousAt |>.mul
    ((cd_density (n := 1)).continuous.continuousAt.comp hg.continuousAt)).mul
    ((hf.fderiv.continuousAt.clm_apply (cd_ham (n := 1) hg).continuousAt).norm.pow 2)

end K3HermanRings.Calculus
end
