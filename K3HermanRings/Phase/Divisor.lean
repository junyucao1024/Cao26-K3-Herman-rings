module

public import K3HermanRings.Phase.Basic
public import KAM.Strip.FourierSeriesVector
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# The divisor of a discrete translation

Herman's equation uses a difference of two translates. The multiplier is
the reciprocal chord length, with no time derivative.
-/

@[expose] public noncomputable section

namespace K3HermanRings

open KAM KAM.Fourier
open scoped Real

theorem character_cpx (k : Mode) (a : Phase) :
    character k (cpx a) = Complex.exp (Complex.I * ((2 * π * pairing k a : ℝ) : ℂ)) := by
  simp only [character, pairing, cpx, Complex.ofReal_mul, Complex.ofReal_sum,
    Complex.ofReal_intCast, Complex.ofReal_ofNat]
  ring_nf

theorem chord_bound (x : ℝ) :
    4 * |x - (round x : ℝ)| ≤ ‖Complex.exp (Complex.I * ((2 * π * x : ℝ) : ℂ)) - 1‖ := by
  let y := x - (round x : ℝ)
  have hper : Complex.exp (Complex.I * ((2 * π * x : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * π * y : ℝ) : ℂ)) := by
    have he : Complex.I * ((2 * π * x : ℝ) : ℂ) =
        Complex.I * ((2 * π * y : ℝ) : ℂ) + (round x : ℂ) * (2 * π * Complex.I) := by
      unfold y
      push_cast
      ring
    rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hy : |y| ≤ 1 / 2 := abs_sub_round x
  have hh : |π * y| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith [mul_le_mul_of_nonneg_left hy Real.pi_pos.le]
  rw [hper, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2 * π * y / 2 = π * y by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos] : |π * y| ≤ π)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.mul_le_sin (abs_nonneg _) hh)
    (by norm_num : (0:ℝ) ≤ 2))
  rw [abs_mul, abs_of_pos Real.pi_pos]
  change 4 * |y| ≤ _
  exact le_of_eq (by field_simp; ring)

def multiplier (a : Phase) (k : Mode) : ℂ := (character k (cpx a) - 1)⁻¹

theorem DC.chord {a : Phase} {γ : ℝ} (h : DC γ a) (k : Mode) (hk : k ≠ 0) :
    γ / ‖k‖ ^ 3 ≤ ‖character k (cpx a) - 1‖ := by
  rw [character_cpx]
  refine ((DC_iff _ _).mp h k hk (round (pairing k a))).trans ?_
  exact (by linarith [abs_nonneg (pairing k a - (round (pairing k a) : ℝ))] :
    |pairing k a - (round (pairing k a) : ℝ)| ≤
      4 * |pairing k a - (round (pairing k a) : ℝ)|).trans (chord_bound _)

theorem DC.nonresonant {a : Phase} {γ : ℝ} (h : DC γ a) (hg : 0 < γ)
    (k : Mode) (hk : k ≠ 0) : character k (cpx a) - 1 ≠ 0 :=
  norm_pos_iff.mp ((div_pos hg (pow_pos (norm_pos_iff.mpr hk) 3)).trans_le (h.chord k hk))

theorem DC.multiplier_le {a : Phase} {γ : ℝ} (h : DC γ a) (hg : 0 < γ)
    (k : Mode) : ‖multiplier a k‖ ≤ modeSize k ^ 3 / γ := by
  rw [multiplier, norm_inv]
  by_cases hk : k = 0
  · simp [hk, character_zero, modeSize]
  have hnorm : ‖k‖ ≤ modeSize k := by
    refine (pi_norm_le_iff_of_nonneg (modeSize_nonneg k)).mpr fun i => ?_
    rw [← Int.norm_cast_real, Real.norm_eq_abs]
    exact abs_coord_le_modeSize k i
  calc
    _ ≤ (γ / ‖k‖ ^ 3)⁻¹ :=
      (inv_le_inv₀ (norm_pos_iff.mpr (h.nonresonant hg k hk))
        (div_pos hg (pow_pos (norm_pos_iff.mpr hk) 3))).mpr (h.chord k hk)
    _ ≤ modeSize k ^ 3 / γ := by rw [inv_div]; gcongr

end K3HermanRings
end
