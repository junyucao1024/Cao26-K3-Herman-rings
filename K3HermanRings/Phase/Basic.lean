module

public import K3HermanRings.Phase
public import KAM.Strip.FourierBasic
import Mathlib.Tactic

/-! # Quotients and the factor of 2π -/

public noncomputable section

namespace K3HermanRings

open scoped Real

@[simp] theorem real_cpx (x : Phase) : real (cpx x) = x := rfl

@[simp] theorem cpx_zero : cpx 0 = 0 := by ext i; simp [cpx]

@[simp] theorem cpx_add (x y : Phase) : cpx (x + y) = cpx x + cpx y := by
  ext i; simp [cpx]

@[simp] theorem cpx_sub (x y : Phase) : cpx (x - y) = cpx x - cpx y := by
  ext i; simp [cpx]

@[simp] theorem cpx_neg (x : Phase) : cpx (-x) = -cpx x := by
  ext i; simp [cpx]

@[fun_prop] theorem continuous_cpx : Continuous cpx := by unfold cpx; fun_prop
@[fun_prop] theorem continuous_real : Continuous real := by unfold real; fun_prop

@[simp] theorem norm_cpx (x : Phase) : ‖cpx x‖ = ‖x‖ := by
  simp [Pi.norm_def, cpx]

theorem norm_real_le (z : CPhase) : ‖real z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
    (Complex.abs_re_le_norm (z i)).trans (norm_le_pi_norm z i)

@[fun_prop] theorem continuous_tor : Continuous tor := KAM.continuous_torusProj
theorem surjective_tor : Function.Surjective tor := KAM.surjective_torusProj
theorem isOpenMap_tor : IsOpenMap tor := KAM.isOpenMap_torusProj

@[simp] theorem tor_add (x y : Phase) : tor (x + y) = tor x + tor y := rfl
@[simp] theorem tor_sub (x y : Phase) : tor (x - y) = tor x - tor y := rfl
@[simp] theorem tor_neg (x : Phase) : tor (-x) = -tor x := rfl
@[simp] theorem tor_zero : tor 0 = 0 := rfl

theorem dotMod_tor (k : Mode) (a : Phase) :
    dotMod k (tor a) = (pairing k a : AddCircle (1 : ℝ)) := by
  simp only [dotMod, tor, pairing, Fin.sum_univ_two, ← AddCircle.coe_zsmul, zsmul_eq_mul,
    AddCircle.coe_add]

theorem DC_iff (γ : ℝ) (a : Phase) :
    DC γ a ↔ ∀ k : Mode, k ≠ 0 → ∀ j : ℤ, γ / ‖k‖ ^ 3 ≤ |pairing k a - (j : ℝ)| := by
  simp only [DC, torusDC, dotMod_tor, UnitAddCircle.norm_eq]
  exact ⟨fun h k hk j => (h k hk).trans (round_le _ j),
    fun h k hk => h k hk (round (pairing k a))⟩

theorem radians_DC (γ : ℝ) (a : Phase) :
    AngleDC (2 * π * γ) (radians a) ↔ DC γ a := by
  rw [DC_iff, AngleDC]
  refine forall_congr' fun k => forall_congr' fun _ => forall_congr' fun j => ?_
  have h : pairing k (radians a) - (j : ℝ) * (2 * π) =
      2 * π * (pairing k a - (j : ℝ)) := by
    simp only [pairing, radians, Fin.sum_univ_two]
    ring
  rw [h, abs_mul, abs_of_pos (by positivity : 0 < 2 * π), mul_div_assoc,
    mul_le_mul_iff_right₀ (by positivity : 0 < 2 * π)]

theorem DC.neg {a : Phase} {γ : ℝ} (h : DC γ a) : DC γ (-a) := by
  rw [DC_iff] at *
  intro k hk j
  have he : -(pairing k (-a) - (j : ℝ)) = pairing k a - ((-j : ℤ) : ℝ) := by
    simp only [pairing, Pi.neg_apply, Fin.sum_univ_two, Int.cast_neg]
    ring
  rw [← abs_neg, he]
  exact h k hk (-j)

end K3HermanRings
end
