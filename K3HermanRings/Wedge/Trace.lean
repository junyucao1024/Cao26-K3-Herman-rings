module

public import K3HermanRings.Wedge.Mixed
import Mathlib.Tactic

/-! # Transferring a decomposition of forms to their mixed products -/

@[expose] public noncomputable section

namespace K3HermanRings.Wedge

open Projective Geometry Model Penteract Deck Intersection Pencil Set Filter MeasureTheory
  K3HermanRings.Lattice Volume Green K3HermanRings.Maximal
open scoped Topology Real ContDiff

variable {s : Param}

variable (h : Good s) (d : Bool) (n m : ℕ) (P : Pencil s) {F G : Surface s → ℝ}

theorem probe {U : Set CPhase} {j : CPhase → Surface s} (hj : Chart U j)
    {x} (hx : x ∈ U) {i} (hi : (P (j x)).rep i ≠ 0) :
    ‖Residue.omega j x‖^2 * against h d n P (j x) =
      Calculus.density (P.localFun j i x) *
        Green.normalized h d n ⟨U,j,x,Calculus.ham (P.localFun j i) x,hj,hx⟩ := by
  simp only [Green.normalized,Pi.smul_apply,smul_eq_mul,density_probe,densityAt,against]
  rw [mul_left_comm,mul_left_comm _ (q^n)]
  congr 1
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Form.product h _ P hj hx hi

theorem split (p : Surface s) :
    against h d n P p = (1-Green.weight n) * against h d 0 P p +
      Green.weight n * against h d 1 P p + Form.coeff h (ddc (smooth_potential h d n)) P p := by
  obtain ⟨U,j,x,hx,hj,rfl⟩ := atlas h p
  have hi := digit_ne (P (j x))
  apply mul_left_cancel₀ (sq_pos h hj hx).ne'
  rw [mul_add,mul_add,mul_left_comm _ (1-Green.weight n),mul_left_comm _ (Green.weight n),
    probe h d n P hj hx hi,probe h d 0 P hj hx hi,probe h d 1 P hj hx hi,
    Form.product h _ P hj hx hi,Green.decomposition]
  simp only [Green.normalized,Pi.smul_apply,smul_eq_mul,show time d 0 = 0 by cases d <;> simp [time],
    pow_zero,pow_one,ddc]
  ring

def testTrace (h : Good s) (d : Bool) (m : ℕ) (hF : Smooth F) (p : Surface s) :=
  q^m * ∑ j, Form.coeff h (ddc hF) (shift h (time (!d) m) (H s j)) p

theorem cont_trace (hF : Smooth F) : Continuous (testTrace h d m hF) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ => Form.coeff_cont _ _ _)

theorem expand (p : Surface s) :
    density h d n m p = (1-Green.weight n) * density h d 0 m p + Green.weight n * density h d 1 m p +
      testTrace h d m (smooth_potential h d n) p := by
  simp only [density,split h d n,testTrace,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem bound (hF : Smooth F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m p, |testTrace h d m hF p| ≤ C * density h d 0 m p := by
  obtain ⟨C,hc,he⟩ := dominated h hF
  refine ⟨C,hc,fun m p => ?_⟩
  rw [testTrace,abs_mul,abs_of_pos (pow_pos q_pos _),density,mul_left_comm C,Finset.mul_sum _ _ C]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (pow_pos q_pos _).le
  exact Finset.sum_le_sum fun _ _ => by rw [base]; exact he _ _

end K3HermanRings.Wedge
end
