module

public import K3HermanRings.Numerals
public import K3HermanRings.Lattice.Matrices
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Tactic

/-! # Characteristic polynomials and the expanding eigenvalue -/

@[expose] public noncomputable section

open scoped K3HermanRings.Numerals

namespace K3HermanRings.Lattice

open Polynomial Matrix
open scoped Real ENNReal

theorem gram_charpoly :
    gram.charpoly = (X - 6) * (X + 2)^3 := by
  rw [charpoly,det_succ_row_zero,Fin.sum_univ_four]
  norm_num [det_fin_three,charmatrix_apply,diagonal_apply,Fin.succAbove,gram,Fin.ext_iff,Polynomial.C_ofNat]
  ring

theorem charpoly_T :
    MT.charpoly = (X + 1)^2 * (X^2 - 14*X + 1) := by
  rw [charpoly,det_succ_row_zero,Fin.sum_univ_four]
  norm_num [det_fin_three,charmatrix_apply,diagonal_apply,Fin.succAbove,MT,Fin.ext_iff,Polynomial.C_ofNat]
  ring

def growth : ℝ := 7 + 4 * √3

theorem large : 1 < growth := by
  unfold growth
  linarith [Real.sqrt_nonneg 3]

theorem pos : 0 < growth := zero_lt_one.trans large
theorem shrink : growth⁻¹ = 7 - 4 * √3 := by
  apply inv_eq_of_mul_eq_one_right
  unfold growth
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

theorem roots : growth + growth⁻¹ = 14 := by rw [shrink,growth]; ring

theorem eigen_equation : growth ^ 2 - 14 * growth + 1 = 0 := by
  have he := congrArg (fun x : ℝ => x * growth) roots
  simp only [add_mul,inv_mul_cancel₀ pos.ne'] at he
  linarith

def complexMatrix := MT.map (algebraMap ℝ ℂ)

theorem spectrum_T (z : ℂ) : z ∈ spectrum ℂ complexMatrix ↔
    z = -1 ∨ z = growth ∨ z = (growth⁻¹ : ℝ) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,complexMatrix,charpoly_map,charpoly_T,IsRoot]
  have he : z^2 - 14*z + 1 = (z - growth) * (z - (growth⁻¹ : ℝ)) := by
    have hh : (growth : ℂ) + ((growth⁻¹ : ℝ) : ℂ) = 14 := by exact_mod_cast roots
    have hh' : (growth : ℂ) * ((growth⁻¹ : ℝ) : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ pos.ne'
    linear_combination z * hh - hh'
  simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_sub,
    map_X,Polynomial.map_one,Polynomial.map_ofNat,eval_mul,eval_pow,eval_add,eval_sub,eval_X,eval_one,eval_ofNat,
    he,mul_eq_zero,sq_eq_zero_iff,sub_eq_zero,eq_neg_iff_add_eq_zero]

theorem radius :
    spectralRadius ℂ complexMatrix = ENNReal.ofReal growth := by
  rw [spectralRadius_def,quasispectrum_eq_spectrum_union_zero]
  refine le_antisymm (iSup₂_le fun z hz => ?_) ?_
  · rw [Set.mem_union,spectrum_T,Set.mem_singleton_iff] at hz
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    rcases hz with (rfl|rfl|rfl)|rfl
    · simpa using large.le
    · simp [Real.norm_eq_abs,abs_of_pos pos]
    · simpa [Real.norm_eq_abs,abs_of_pos pos] using
        (inv_le_one_of_one_le₀ large.le).trans large.le
    · simpa using pos.le
  · have hz : (growth : ℂ) ∈ spectrum ℂ complexMatrix ∪ {0} :=
      Or.inl ((spectrum_T _).mpr (Or.inr (Or.inl rfl)))
    exact le_iSup₂_of_le _ hz (by rw [← ofReal_norm]; simp [Real.norm_eq_abs,abs_of_pos pos])

end K3HermanRings.Lattice
end
