module

public import K3HermanRings.Model.Cayley
public import K3HermanRings.Penteract.Uniform
import Mathlib.Tactic

/-!
# Tuning the singular models

We use the inverse angle map on the square of admissible phases. This
changes coordinates before the fixed-point argument. The central
counterterm in these coordinates has derivative the identity.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Model

open Set Filter Metric Penteract
open scoped Real Topology

def window : Set Phase := {a | ∀ i, |a i| < 1/2 ∧ a i ≠ 0}

def tune (a : Phase) : Phase := fun i => Real.tan (π * a i)

def center (a : Phase) : Param := central (tune a)

def frequency (t : Phase) : Phase := fun i => Real.arctan (t i) / π

def smooth (v : Param) (p : ℝ × Phase) : Param := pencil center v p.1 p.2

theorem window_open : IsOpen window := by
  simp only [window, ofPred_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  exact (isOpen_lt (continuous_apply i).abs continuous_const).inter
    (isOpen_ne_fun (continuous_apply i) continuous_const)

theorem in_window : (fun _ => (1/4:ℝ)) ∈ window := by intro i; norm_num

variable {a t : Phase}

theorem angle_range (h : a ∈ window) (i : Digit) :
    π * a i ∈ Ioo (-(π/2)) (π/2) := by
  have hi := abs_lt.mp (h i).1
  constructor <;> nlinarith [Real.pi_pos,hi.1,hi.2]

theorem cs_ne (h : a ∈ window) (i : Digit) : cs (a i) ≠ 0 := by
  rw [cs_real]
  exact_mod_cast (Real.cos_pos_of_mem_Ioo (angle_range h i)).ne'

theorem sn_ne (h : a ∈ window) (i : Digit) : sn (a i) ≠ 0 := by
  rw [sn_real,Complex.ofReal_ne_zero]
  have hr := angle_range h i
  rw [Ne, Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hr.1,Real.pi_pos])
    (by linarith [hr.2,Real.pi_pos])]
  exact mul_ne_zero Real.pi_ne_zero (h i).2

theorem tune_continuous : ContinuousOn tune window := by
  intro a ha
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro i
  exact (Real.continuousAt_tan.mpr (Real.cos_pos_of_mem_Ioo (angle_range ha i)).ne').comp_of_eq
    (show ContinuousAt (fun b : Phase => π * b i) a from
      ((continuous_const (y := π)).mul (continuous_apply i)).continuousAt) rfl

theorem frequency_tune (h : a ∈ window) : frequency (tune a) = a := by
  funext i
  have hh := angle_range h i
  rw [frequency,tune,Real.arctan_tan hh.1 hh.2]
  field_simp

theorem tune_frequency (t : Phase) : tune (frequency t) = t := by
  funext i
  rw [tune,frequency,show π * (Real.arctan (t i) / π) = Real.arctan (t i) by field_simp,
    Real.tan_arctan]

theorem radians_frequency (t : Phase) (i : Digit) :
    radians (frequency t) i = 2 * Real.arctan (t i) := by
  rw [radians,frequency]
  field_simp

theorem frequency_mem (h : ∀ i, t i ≠ 0) : frequency t ∈ window := by
  intro i
  constructor
  · rw [frequency, abs_div, abs_of_pos Real.pi_pos, div_lt_iff₀ Real.pi_pos, abs_lt]
    constructor <;> linarith [Real.neg_pi_div_two_lt_arctan (t i),Real.arctan_lt_pi_div_two (t i)]
  · exact div_ne_zero (by simpa using h i) Real.pi_ne_zero

theorem smooth_zero (v : Param) (a : Phase) : smooth v (0,a) = center a := by
  simp [smooth,pencil]

theorem smooth_continuous (v : Param) (h : a ∈ window) : ContinuousAt (smooth v) (0,a) := by
  have ht : ContinuousAt tune a := tune_continuous.continuousAt (window_open.mem_nhds h)
  have h₀ : ContinuousAt (fun p : ℝ × Phase => center p.2) (0,a) :=
    (central_continuous.continuousAt.comp ht).comp_of_eq continuousAt_snd rfl
  have h₁ : ContinuousAt (fun p : ℝ × Phase => p.1 • v) (0,a) := by fun_prop
  exact h₀.add h₁

/-- Positive and negative smoothings, uniformly over the closed phase box. -/
theorem good_pencil :
    ∃ v : Param, v ≠ 0 ∧ ∃ x : Phase, ∃ δ > (0:ℝ), closedBall x δ ⊆ window ∧
      ∀ b ∈ closedBall x δ, ∀ l : ℝ, l ≠ 0 → |l| ≤ δ → Good (smooth v (l,b)) :=
  uniform_ball (c := center) window_open (central_continuous.comp_continuousOn tune_continuous)
    in_window (central_not_good _)

end K3HermanRings.Model
end
