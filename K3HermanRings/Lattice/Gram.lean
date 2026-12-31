module

public import K3HermanRings.Intersection.Degree
import Mathlib.Tactic

/-!
# The rank-four system of numerical divisor classes

We evaluate a pencil against all holomorphic pencils, so a dependence
modulo exact forms would give an actual linear dependence here. The
four tests from the ambient product already suffice to rule it out.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Lattice

open Intersection Pencil Penteract Deck
open scoped Real

abbrev Ax := Fin 4

def H (s : Param) : Ax → Pencil s := ![left s 0,right s 0,left s 1,right s 1]

variable {s : Param} (h : Good s)

theorem cross_mass (i l : Digit) : mass h (left s i) (right s l) = 2 * π^2 := by
  have hm : mass h ((left s i).pre (A_regular h)) (right s l) =
      mass h (left s i) (right s l) := mass_A h _ (right s l)
  have he := action_A h (right s l) i
  rw [hm] at he
  fin_cases l
  · change _ + _ = 2 * mass h (right s 0) (right s 0) +
      2 * mass h (right s 1) (right s 0) at he
    rw [mass_self,mass_symm h (right s 1),double_area h] at he
    linarith
  · change _ + _ = 2 * mass h (right s 0) (right s 1) +
      2 * mass h (right s 1) (right s 1) at he
    rw [mass_self,double_area h] at he
    linarith

theorem first_mass : mass h (left s 0) (left s 1) = 2 * π^2 := by
  have hm : mass h ((right s 0).pre (B_regular h)) (left s 1) =
      mass h (right s 0) (left s 1) := mass_B h _ (left s 1)
  have he := action_B h (left s 1) 0
  rw [hm,mass_self,mass_symm h (right s 0),cross_mass h] at he
  linarith

theorem gram_raw (i j : Ax) : mass h (H s i) (H s j) = if i = j then 0 else 2 * π^2 := by
  have hc (i j : Digit) : mass h (right s i) (left s j) = 2 * π^2 :=
    (mass_symm h _ _).trans (cross_mass h j i)
  have ha := (mass_symm h (left s 1) (left s 0)).trans (first_mass h)
  have hb := (mass_symm h (right s 1) (right s 0)).trans (double_area h)
  fin_cases i <;> fin_cases j <;>
    simp [H,mass_self,cross_mass,hc,first_mass,double_area,ha,hb]

def numerical (h : Good s) (P : Pencil s) (Q : Pencil s) := mass h P Q / π^2

def classes (h : Good s) (i : Ax) := numerical h (H s i)

def gram : Matrix Ax Ax ℝ := Matrix.of fun i j => if i = j then 0 else 2

theorem intersection (i j : Ax) : classes h i (H s j) = gram i j := by
  rw [classes,numerical,gram_raw,gram,Matrix.of_apply]
  split
  · rw [zero_div]
  · rw [mul_div_cancel_right₀ _ (by positivity)]

theorem gram_kernel (a : Ax → ℝ) (he : ∀ j, ∑ i, a i * gram i j = 0) : ∀ i, a i = 0 := by
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  have h3 := he 3
  norm_num [Fin.sum_univ_four,gram] at h0 h1 h2 h3
  intro i
  fin_cases i <;> simp <;> linarith

theorem independent : LinearIndependent ℝ (classes h) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  apply gram_kernel
  intro j
  have hh := congrFun ha (H s j)
  simpa [Finset.sum_apply,intersection] using hh

theorem independent_int : LinearIndependent ℤ (classes h) := (independent h).restrict_scalars'
  (R := ℤ)

def span (h : Good s) := Submodule.span ℝ (Set.range (classes h))

theorem rank_four : Module.finrank ℝ (span h) = 4 := by
  exact (finrank_span_eq_card (independent h)).trans (Fintype.card_fin 4)

/-- This also tests any larger space of divisor classes in which the
intersection with the four pullbacks is a linear functional. -/
theorem rank_bound {D : Type*} [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
    (c : Ax → D) (pair : Ax → D →ₗ[ℝ] ℝ)
    (hc : ∀ i j, pair j (c i) = numerical h (H s i) (H s j)) :
    4 ≤ Module.finrank ℝ D := by
  have hi : LinearIndependent ℝ c := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    apply gram_kernel
    intro j
    have he := congrArg (pair j) ha
    have ht (i) : pair j (c i) = gram i j := (hc i j).trans (intersection h i j)
    simpa [map_sum,map_smul,ht] using he
  simpa [Ax] using hi.fintype_card_le_finrank

end K3HermanRings.Lattice
end
