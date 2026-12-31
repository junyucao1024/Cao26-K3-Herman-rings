module

public import K3HermanRings.Lattice.Spectrum
import Mathlib.Tactic

/-!
# Degrees of the graphs of the iterates

We use the sum of the four ambient Fubini–Study forms as polarization.
No assertion that these four pencils exhaust the Picard group is needed.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Lattice

open Intersection Pencil Penteract Deck Projective
open scoped Real

variable {s : Param} (h : Good s) (P Q : Pencil s)

def shift (h : Good s) (n : ℤ) (P : Pencil s) : Pencil s :=
  P.pre ((Rotation.deck h).power n).regular

theorem shift_apply (n : ℤ) (p) : shift h n P p = P ((T h ^ n) p) := rfl

@[simp] theorem shift_zero : shift h 0 P = P := by
  cases P
  simp [shift,pre,Function.comp_def]

theorem shift_add (n m : ℤ) : shift h (n + m) P = shift h m (shift h n P) := by
  simp [shift,pre,Function.comp_def,zpow_add]

@[simp] theorem shift_one : shift h 1 P = P.pre (T_regular h) := by
  simp [shift,pre]

theorem mass_shift (n : ℤ) : mass h (shift h n P) (shift h n Q) = mass h P Q := mass_T h _ _ n

theorem move (n : ℤ) : mass h (shift h n P) Q = mass h P (shift h (-n) Q) := by
  rw [← mass_shift h (shift h n P) Q (-n),← shift_add,add_neg_cancel,shift_zero]

def entry (h : Good s) (P : Pencil s) (n : ℕ) (i : Ax) := mass h (shift h n (H s i)) P

def row (h : Good s) (P : Pencil s) (n : ℕ) := ∑ i, entry h P n i

theorem entry_step (n : ℕ) (j : Ax) :
    entry h P (n+1) j = ∑ i, MT i j * entry h P n i := by
  unfold entry
  rw [Nat.cast_add,Nat.cast_one,add_comm,shift_add,shift_one,move,matrix_T]
  simp_rw [← move]

theorem row_step (n : ℕ) : row h P (n+2) = 14 * row h P (n+1) - row h P n := by
  simp only [row,entry_step h P (n+1),entry_step h P n,Fin.sum_univ_four]
  norm_num [MT]
  ring

def degree (h : Good s) (n : ℕ) := ∑ j, row h (H s j) n

theorem degree_zero : degree h 0 = 24 * π^2 := by
  norm_num [degree,row,entry,Fin.sum_univ_four,gram_raw]
  ring

theorem degree_one : degree h 1 = 168 * π^2 := by
  unfold degree row
  simp_rw [entry_step h _ 0]
  norm_num [entry,Fin.sum_univ_four,MT,gram_raw]
  ring

theorem degree_step (n : ℕ) : degree h (n+2) = 14 * degree h (n+1) - degree h n := by
  simp only [degree,row_step,Finset.sum_sub_distrib,← Finset.mul_sum]

theorem degree_formula (n : ℕ) :
    degree h n = 12 * π^2 * (growth^n + (growth⁻¹)^n) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [degree_zero]; ring
  | one => rw [degree_one,pow_one,pow_one,roots]; ring
  | more n ih ih' =>
    have hi : (growth⁻¹)^2 - 14 * growth⁻¹ + 1 = 0 := by
      have hu := mul_inv_cancel₀ pos.ne'
      linear_combination growth⁻¹ * roots - hu
    rw [degree_step,ih,ih',pow_add,pow_add,pow_succ,pow_succ]
    linear_combination -12 * π^2 * growth^n * eigen_equation - 12 * π^2 * (growth⁻¹)^n * hi

theorem degree_pos (n : ℕ) : 12 * π^2 * growth^n ≤ degree h n := by
  rw [degree_formula,mul_add]
  have := pos
  exact le_add_of_nonneg_right (by positivity)

theorem degree_le (n : ℕ) : degree h n ≤ 24 * π^2 * growth^n := by
  rw [degree_formula]
  have hp := pos
  have hn := pow_le_pow_left₀ (inv_nonneg.mpr hp.le)
    ((inv_le_one_of_one_le₀ large.le).trans large.le) n
  linarith [mul_le_mul_of_nonneg_left hn (sq_nonneg π)]

end K3HermanRings.Lattice
end
