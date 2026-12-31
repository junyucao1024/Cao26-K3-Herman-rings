module

public import K3HermanRings.Model.Central
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic

/-!
# Cayley coordinates on real and complex projective lines

Angles are in turns, so their homogeneous representatives have argument
π times the angle. An integer shift multiplies both entries by one sign.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Model

open scoped Real

def sn (z : ℂ) := Complex.sin (π * z)
def cs (z : ℂ) := Complex.cos (π * z)
def cayley (z : ℂ) : PairVec ℂ := ![cs z,sn z]

@[simp] theorem sn_zero : sn 0 = 0 := by simp [sn]
@[simp] theorem cs_zero : cs 0 = 1 := by simp [cs]
@[simp] theorem sn_neg (z : ℂ) : sn (-z) = -sn z := by simp [sn]
@[simp] theorem cs_neg (z : ℂ) : cs (-z) = cs z := by simp [cs]
@[simp] theorem sn_real (t : ℝ) : sn t = (Real.sin (π*t) : ℂ) := by simp [sn]
@[simp] theorem cs_real (t : ℝ) : cs t = (Real.cos (π*t) : ℂ) := by simp [cs]

theorem sn_sub (x y : ℂ) : sn (x-y) = sn x * cs y - cs x * sn y := by
  simp only [sn,cs,mul_sub,Complex.sin_sub]

theorem cs_sub (x y : ℂ) : cs (x-y) = cs x * cs y + sn x * sn y := by
  simp only [sn,cs,mul_sub,Complex.cos_sub]

@[simp] theorem sn_star (x : ℂ) : sn (star x) = star (sn x) := by
  simp [sn,← Complex.sin_conj]

@[simp] theorem cs_star (x : ℂ) : cs (star x) = star (cs x) := by
  simp [cs,← Complex.cos_conj]

@[simp] theorem cayley_star (x : ℂ) : cayley (star x) = star (cayley x) := by
  funext i
  fin_cases i
  · exact cs_star x
  · exact sn_star x

theorem cayley_ne (x : ℂ) : cayley x ≠ 0 := by
  intro h
  have h₀ : cs x = 0 := congrFun h 0
  have h₁ : sn x = 0 := congrFun h 1
  have he : cs x ^ 2 + sn x ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
  simp [h₀,h₁] at he

@[simp] theorem sn_int (n : ℤ) : sn n = 0 := by
  rw [sn,mul_comm,Complex.sin_int_mul_pi]

@[simp] theorem cs_int_sq (n : ℤ) : cs n ^ 2 = 1 := by
  have he : cs n ^ 2 + sn n ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
  simpa using he

theorem cayley_shift (x : ℂ) (n : ℤ) : cayley (x+n) = cs n • cayley x := by
  funext i
  rw [← sub_neg_eq_add]
  fin_cases i
  · change cs (x - -(n:ℂ)) = cs n * cs x
    rw [cs_sub, cs_neg, sn_neg, sn_int]
    ring
  · change sn (x - -(n:ℂ)) = cs n * sn x
    rw [sn_sub, cs_neg, sn_neg, sn_int]
    ring

theorem sn_eq_zero (x : ℂ) : sn x = 0 ↔ ∃ n : ℤ, x = n := by
  rw [sn, Complex.sin_eq_zero_iff]
  apply exists_congr
  intro n
  rw [mul_comm (n : ℂ), mul_right_inj' (by exact_mod_cast Real.pi_ne_zero : (π:ℂ) ≠ 0)]

theorem cayley_bilinear (t x y : ℂ) :
    bilinear t (cayley x) (cayley y) = sn (x-y) - t * cs (x-y) := by
  simp [bilinear,cayley,sn_sub,cs_sub,add_comm]

theorem scaled_bilinear {a : ℝ} (h : cs a ≠ 0) (x y : ℂ) :
    cs a * bilinear (Real.tan (π*a) : ℂ) (cayley x) (cayley y) = sn (x-y-a) := by
  have he : (Real.tan (π*a) : ℂ) = sn a / cs a := by simp [Real.tan_eq_sin_div_cos]
  rw [he, cayley_bilinear, sn_sub (x-y)]
  field_simp

end K3HermanRings.Model
end
