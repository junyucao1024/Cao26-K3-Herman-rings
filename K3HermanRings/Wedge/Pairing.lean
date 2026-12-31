module

public import K3HermanRings.Wedge.Trace
import Mathlib.Tactic

/-! # Mixed integrals against smooth tests -/

@[expose] public noncomputable section

namespace K3HermanRings.Wedge

open Projective Geometry Model Penteract Deck Intersection Pencil Set Filter MeasureTheory
  K3HermanRings.Lattice Volume Green K3HermanRings.Maximal
open scoped Topology Real ContDiff

variable {s : Param}

variable (h : Good s) (d : Bool) (n m : ℕ) {F G : Surface s → ℝ}

theorem integrable (hF : Continuous F) : Integrable F (area h) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def pair (h : Good s) (d : Bool) (n m : ℕ) (F : Surface s → ℝ) :=
  ∫ p, F p * density h d n m p ∂area h

theorem switch : pair h d n m F = pair h (!d) m n F := by
  unfold pair
  rw [symm h d n m]

def test (h : Good s) (d : Bool) (m : ℕ) (hF : Smooth F) (G : Surface s → ℝ) :=
  ∫ p, G p * testTrace h d m hF p ∂area h

theorem test_sum (hF : Smooth F) (hG : Continuous G) :
    test h d m hF G = q^m * ∑ j, dual h (shift h (time (!d) m) (H s j)) hF G := by
  simp only [test,testTrace,mul_left_comm (G _) (q^m)]
  rw [integral_const_mul]
  simp only [Finset.mul_sum (Finset.univ : Finset Ax) _ (G _)]
  exact congrArg _ (integral_finsetSum _ fun _ _ => integrable h (dual_cont h _ hF hG))

theorem test_swap (hF : Smooth F) (hG : Smooth G) : test h d m hF G = test h d m hG F := by
  rw [test_sum h d m hF (hG.cont h),test_sum h d m hG (hF.cont h)]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => dual_swap h _ hF hG)

theorem pair_split (hF : Smooth F) :
    pair h d n m F = (1-Green.weight n) * pair h d 0 m F + Green.weight n * pair h d 1 m F +
      test h d m hF (potential h d n) := by
  rw [test_swap h d m hF (smooth_potential h d n)]
  have hi (k) (c : ℝ) : Integrable (fun p => c * (F p * density h d k m p)) (area h) :=
    (integrable h ((hF.cont h).mul (continuous _ _ _ _))).const_mul _
  have hj : Integrable (fun p => F p * testTrace h d m (smooth_potential h d n) p) (area h) :=
    integrable h ((hF.cont h).mul (cont_trace h d m (smooth_potential h d n)))
  unfold pair test
  simp only [expand h d n,mul_add,mul_left_comm (F _) (1-Green.weight n),
    mul_left_comm (F _) (Green.weight n)]
  rw [integral_add _ hj,integral_add (hi 0 _) (hi 1 _),
    integral_const_mul,integral_const_mul]
  exact (hi 0 _).add (hi 1 _)

theorem estimate {B : ℝ} (hB : 0 ≤ B) (hG : Continuous G)
    (he : ∀ p, |G p| ≤ B * density h d n m p) :
    |∫ p, G p ∂area h| ≤ B * (24 * π^2) := by
  apply abs_integral_le_integral_abs.trans
  apply (integral_mono (integrable h hG.abs) ((integrable h (continuous h d n m)).const_mul B) he).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (mass_bound h d n m) hB

theorem pair_bound (A : C(Surface s,ℝ)) :
    |pair h d n m A| ≤ ‖A‖ * (24 * π^2) := by
  apply estimate h d n m (norm_nonneg A) (A.continuous.mul (continuous _ _ _ _))
  intro p
  rw [Pi.mul_apply,abs_mul,abs_of_nonneg (nonnegative h d n m p)]
  exact mul_le_mul_of_nonneg_right (A.norm_coe_le_norm _) (nonnegative _ _ _ _ _)

end K3HermanRings.Wedge
end
