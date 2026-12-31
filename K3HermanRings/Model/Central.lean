module

public import K3HermanRings.Numerals
public import K3HermanRings.Model.Binary
import Mathlib.Tactic

/-!
# The singular two-parameter family

The tensor below is a point of the same real 32-dimensional space as the
smoothing direction. We check its two contractions before using the
factorization, including the sign of each mixed term.
-/

@[expose] public noncomputable section

open scoped K3HermanRings.Numerals

namespace K3HermanRings.Model

open Penteract

def bilinear {K : Type} [CommRing K] (t : K) (x y : PairVec K) :=
  x 1 * y 0 - x 0 * y 1 - t * (x 1 * y 1 + x 0 * y 0)

def entries (t : ℝ) (i j : Digit) :=
  if i = j then -t else if i = 1 then (1:ℝ) else -1

def central (t : Phase) : Param := fun k =>
  if k 4 = 0 then entries 0 (k 0) (k 1) * entries (t 1) (k 2) (k 3)
  else entries (t 0) (k 0) (k 1) * entries 0 (k 2) (k 3)

theorem central_continuous : Continuous central := by
  apply continuous_pi
  intro i
  unfold central entries
  split_ifs <;> fun_prop

theorem central_affine (u t : Phase) (l : ℝ) :
    central (u + l • t) = central u + l • (central t - central 0) := by
  funext i
  simp only [central,entries,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.zero_apply]
  split_ifs <;> ring

set_option maxHeartbeats 800000 in
theorem form_central (t : Phase) (x y z w e : PairVec ℂ) :
    form (baseChange (central t)) x y z w e =
      bilinear 0 x y * bilinear (t 1 : ℂ) z w * e 0 +
      bilinear (t 0 : ℂ) x y * bilinear 0 z w * e 1 := by
  rw [form_eq,tensor_sum]
  simp [central,baseChange,entries,Fin.sum_univ_two,bilinear]
  ring

theorem equations_central (t : Phase) (x y z w : PairVec ℂ) :
    equations (baseChange (central t)) x y z w =
      ![bilinear 0 x y * bilinear (t 1 : ℂ) z w,
        bilinear (t 0 : ℂ) x y * bilinear 0 z w] := by
  funext i
  fin_cases i <;> simp [equations,form_central]

theorem decomposition (t : Phase) (x y z w : PairVec ℂ) :
    Meets (baseChange (central t)) x y z w ↔
      (bilinear 0 x y = 0 ∧ bilinear 0 z w = 0) ∨
      (bilinear (t 0 : ℂ) x y = 0 ∧ bilinear (t 1 : ℂ) z w = 0) ∨
      (bilinear 0 x y = 0 ∧ bilinear (t 0 : ℂ) x y = 0) ∨
      (bilinear 0 z w = 0 ∧ bilinear (t 1 : ℂ) z w = 0) := by
  rw [Meets,equations_central,funext_iff,Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Pi.zero_apply,mul_eq_zero]
  tauto

def pole : PairVec ℂ := ![1,Complex.I]

theorem pole_ne : pole ≠ 0 := by
  intro he
  simpa [pole] using congrFun he 0

@[simp] theorem bilinear_pole (t : ℂ) : bilinear t pole pole = 0 := by
  simp [bilinear,pole,Complex.I_mul_I]

theorem central_singular (t : Phase) : Critical (baseChange (central t)) := by
  refine ⟨fun _ => pole, fun _ => pole_ne, ?_⟩
  intro i v
  fin_cases i
  · change form _ v pole pole pole pole = 0
    simp [form_central]
  · change form _ pole v pole pole pole = 0
    simp [form_central]
  · change form _ pole pole v pole pole = 0
    simp [form_central]
  · change form _ pole pole pole v pole = 0
    simp [form_central]
  · change form _ pole pole pole pole v = 0
    simp [form_central]

theorem central_not_good (t : Phase) : ¬ Good (central t) := fun h => h.1 (central_singular t)

end K3HermanRings.Model
end
