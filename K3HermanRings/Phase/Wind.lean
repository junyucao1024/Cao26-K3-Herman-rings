module

public import K3HermanRings.Model.Cayley
public import K3HermanRings.Strip.Families
import Mathlib.Tactic

/-!
# The exponential covering map

The product of exponentials in turn coordinates is used both on the
real torus and on complex biannuli. Its fibers are exactly integer translates.
-/

@[expose] public noncomputable section

namespace K3HermanRings

open Model
open scoped Real

def circleExp (z : ℂ) : ℂ := Complex.exp (z * (2 * π * Complex.I))
def wind (z : CPhase) : CPhase := fun i => circleExp (z i)

@[simp] theorem circleExp_zero : circleExp 0 = 1 := by simp [circleExp]
@[simp] theorem circleExp_ne (z : ℂ) : circleExp z ≠ 0 := Complex.exp_ne_zero _
@[simp] theorem wind_zero : wind 0 = 1 := by ext i; simp [wind]

theorem circleExp_add (x y : ℂ) : circleExp (x+y) = circleExp x * circleExp y := by
  rw [circleExp, add_mul, Complex.exp_add]
  rfl

theorem wind_add (x y : CPhase) : wind (x+y) = wind x * wind y :=
  funext fun _ => circleExp_add _ _

theorem circleExp_sub (x y : ℂ) : circleExp (x-y) = circleExp x / circleExp y := by
  rw [circleExp, sub_mul, Complex.exp_sub]
  rfl

theorem wind_sub (x y : CPhase) : wind (x-y) = wind x / wind y :=
  funext fun _ => circleExp_sub _ _

theorem circleExp_eq (x y : ℂ) :
    circleExp x = circleExp y ↔ ∃ n : ℤ, x = y + n := by
  rw [circleExp,circleExp,Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ?_
  have hn : 2 * (π:ℂ) * Complex.I ≠ 0 := by
    have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero
  rw [← add_mul,mul_left_inj' hn]

theorem wind_eq (x y : CPhase) : wind x = wind y ↔ ∃ k, x = y + turn k := by
  simp only [funext_iff,wind,circleExp_eq,Pi.add_apply,turn]
  exact Classical.skolem

@[simp] theorem wind_turn (x : CPhase) (k : Mode) : wind (x + turn k) = wind x :=
  (wind_eq _ _).mpr ⟨k,rfl⟩

theorem sn_sub_zero (x y : ℂ) : sn (x-y) = 0 ↔ circleExp x = circleExp y := by
  rw [sn_eq_zero,circleExp_eq]
  exact exists_congr fun n => by rw [sub_eq_iff_eq_add,add_comm]

theorem wind_cpx_iff (x y : Phase) : wind (cpx x) = wind (cpx y) ↔ tor x = tor y := by
  constructor
  · intro he
    obtain ⟨k,hk⟩ := (wind_eq _ _).mp he
    have hv : x = y + fun i => (k i : ℝ) := by
      funext i
      simpa [cpx, turn] using congrArg Complex.re (congrFun hk i)
    rw [hv, tor_add]
    have hz : tor (fun i => (k i : ℝ)) = 0 := by
      funext i
      have he' : (k i : ℝ) = k i • (1:ℝ) := by simp
      simp only [tor,he',AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, Pi.zero_apply]
    rw [hz,add_zero]
  · intro he
    obtain ⟨k,hk⟩ := KAM.exists_eq_add_intVec_of_torusProj_eq he.symm
    rw [wind_eq]
    refine ⟨k, ?_⟩
    rw [hk,cpx_add]
    rfl

theorem wind_add_cancel {x y z w : CPhase} (hxy : wind x = wind y) (hzw : wind z = wind w) :
    wind (x+z) = wind (y+w) := by rw [wind_add, wind_add,hxy,hzw]

theorem wind_sub_cancel {x y z w : CPhase} (hxy : wind x = wind y) (hzw : wind z = wind w) :
    wind (x-z) = wind (y-w) := by rw [wind_sub, wind_sub,hxy,hzw]

@[fun_prop] theorem circleExp_cont : Continuous circleExp := by unfold circleExp; fun_prop
@[fun_prop] theorem wind_cont : Continuous wind := by
  exact continuous_pi fun _ => circleExp_cont.comp (continuous_apply _)

end K3HermanRings
end
