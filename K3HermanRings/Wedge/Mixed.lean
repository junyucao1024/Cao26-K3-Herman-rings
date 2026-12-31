module

public import K3HermanRings.Green.Domination
public import K3HermanRings.Maximal.Existence
import Mathlib.Tactic

/-! # Mixed products of the positive and negative pullbacks -/

@[expose] public noncomputable section

namespace K3HermanRings.Wedge

open Projective Geometry Model Penteract Deck Intersection Pencil Set Filter MeasureTheory
  K3HermanRings.Lattice Volume Green K3HermanRings.Maximal
open scoped Topology Real ContDiff

variable {s : Param}

variable (h : Good s) (d : Bool) (n m : ℕ) (P : Pencil s)

def against (h : Good s) (d : Bool) (n : ℕ) (P : Pencil s) (p : Surface s) :=
  q^n * ∑ i, mixed h (shift h (time d n) (H s i)) P p

/-- The wedge of the two normalized smooth forms. The first index refers
to the direction d, and the second to its opposite. -/
def density (h : Good s) (d : Bool) (n m : ℕ) (p : Surface s) :=
  q^m * ∑ j, against h d n (shift h (time (!d) m) (H s j)) p

theorem nonnegative (p) : 0 ≤ density h d n m p :=
  mul_nonneg (pow_nonneg q_pos.le _) (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (pow_nonneg q_pos.le _) (Finset.sum_nonneg fun _ _ => mixed_nonneg _ _ _ _))

theorem cont_against : Continuous (against h d n P) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ => mixed_cont _ _ _)

theorem continuous : Continuous (density h d n m) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ => cont_against _ _ _ _)

theorem symm : density h d n m = density h (!d) m n := by
  funext p
  simp only [density,against,← Finset.mul_sum,Bool.not_not]
  rw [mul_left_comm,Finset.sum_comm]
  exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => congrFun (mixed_symm _ _ _) p))

theorem base (p) : against h d 0 P p = Green.trace h P p := by
  simp [against,Green.trace,show time d 0 = 0 by cases d <;> simp [time]]

theorem transport (P Q : Pencil s) (k : ℤ) (p : Surface s) :
    mixed h (shift h k P) (shift h k Q) p = mixed h P Q ((T h ^ k) p) :=
  mixed_pre h P Q ((Rotation.deck h).power k).regular ((Rotation.deck h).power k).inverse
    (fun _ _ hj _ hz => congrArg norm (((Rotation.deck h).power k).volume hj hz)) p

theorem orbit (p : Surface s) : density h true n m p =
    q^(n+m) * energy h (n+m) ((T h ^ (-(m:ℤ))) p) := by
  simp only [density,against,← Finset.mul_sum,energy,time,Bool.not_true,Bool.false_eq_true,
    ↓reduceIte,pow_add,← mul_assoc,mul_comm (q^m) (q^n)]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_)
  rw [← transport,← shift_add,show ((n+m:ℕ):ℤ) + -(m:ℤ) = n by omega,mixed_symm]

theorem volume_preserving (k : ℤ) : MeasurePreserving (T h ^ k) (area h) (area h) :=
  Volume.invariant h fun _ _ hj => ((Rotation.deck h).power k).back.push hj

theorem mass_true : (∫ p, density h true n m p ∂area h) = q^(n+m) * degree h (n+m) := by
  simp_rw [orbit]
  rw [integral_const_mul,(volume_preserving h _).integral_comp (T h ^ (-(m:ℤ))).measurableEmbedding,
    energy_total]

theorem mass : (∫ p, density h d n m p ∂area h) = q^(n+m) * degree h (n+m) := by
  cases d
  · rw [symm,add_comm]; exact mass_true _ _ _
  exact mass_true _ _ _

theorem mass_bound : (∫ p, density h d n m p ∂area h) ≤ 24 * π^2 := by
  rw [mass]
  refine (mul_le_mul_of_nonneg_left (degree_le h _) (pow_nonneg q_pos.le _)).trans ?_
  rw [q,inv_pow,mul_left_comm,inv_mul_cancel₀ (pow_ne_zero _ pos.ne'),mul_one]

end K3HermanRings.Wedge
end
