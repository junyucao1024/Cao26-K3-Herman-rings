module

public import K3HermanRings.Penteract.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# A polynomial change of basis in each binary factor

In each projective chart move the normalized point to a coordinate
vector. The inverse substitution changes the signs of the parameters.
The bad coefficients in these coordinates will be identically zero.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Penteract

open Finset Function

variable {K : Type} [CommRing K]

def row (d : Digit) (t : K) (i : Digit) : PairVec K :=
  fun j => if i = j then 1 else if i = d then t else 0

def chart (d : Word) (t : Slot → K) (w : Word) : Five K :=
  fun i => row (d i) (t i) (w i)

def move (d : Word) (t : Slot → K) (s : Tensor5 K) : Tensor5 K :=
  fun w => contract s (chart d t w)

theorem row_inverse (d : Digit) (t : K) (i j : Digit) :
    ∑ b : Digit, row d (-t) i b * row d t b j = if i = j then 1 else 0 := by
  fin_cases d <;> fin_cases i <;> fin_cases j <;> simp [row, Fin.sum_univ_two]

theorem move_inverse (d : Word) (t : Slot → K) (s : Tensor5 K) : move d (-t) (move d t s) = s := by
  funext w
  simp only [move, contract, chart, Pi.neg_apply, sum_mul]
  have h (u : Word) : (∑ b : Word, s u * (∏ i, row (d i) (t i) (b i) (u i)) *
      ∏ i, row (d i) (-t i) (w i) (b i)) =
      s u * ∏ i, ∑ j, row (d i) (-t i) (w i) j * row (d i) (t i) j (u i) := by
    rw [Fintype.prod_sum, mul_sum]
    exact sum_congr rfl fun b _ => by rw [prod_mul_distrib]; ring
  rw [sum_comm, sum_eq_single w]
  · rw [h]
    simp only [row_inverse, ite_true, prod_const_one, mul_one]
  · intro u _ hne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne.symm
    rw [h, prod_eq_zero (mem_univ i) (by rw [row_inverse, ite_eq_right hi]), mul_zero]
  · simp

theorem contract_scale (s : Tensor5 K) (x : Five K) (c : Slot → K) :
    contract s (fun i => c i • x i) = (∏ i, c i) * contract s x := by
  simp only [contract, Pi.smul_apply, smul_eq_mul, prod_mul_distrib, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem contract_zero_scale {s : Tensor5 K} {x y : Five K}
    (hx : contract s x = 0) (hc : ∀ i, ∃ c : K, y i = c • x i) : contract s y = 0 := by
  choose c h using hc
  rw [show y = fun i => c i • x i from funext h, contract_scale, hx, mul_zero]

section Field

variable {L : Type} [Field L]

theorem normalize {x : Five L} (h : Proper x) :
    ∃ d : Word, ∃ t : Slot → L, ∀ i, ∃ c : L, row (d i) (t i) (d i) = c • x i := by
  have hh (i : Slot) : ∃ j, x i j ≠ 0 := Function.ne_iff.mp (h i)
  choose d hd using hh
  let t := fun i => (x i (d i))⁻¹ * x i (1 - d i)
  refine ⟨d,t,fun i => ⟨(x i (d i))⁻¹, ?_⟩⟩
  funext j
  simp only [row, Pi.smul_apply, smul_eq_mul, ite_true]
  split
  · subst j
    exact (inv_mul_cancel₀ (hd i)).symm
  · rename_i hn
    have hh : ∀ a b : Digit, a ≠ b → 1 - a = b := by decide
    have he := hh _ _ hn
    unfold t
    rw [he]

end Field

end K3HermanRings.Penteract
end
