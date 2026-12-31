module

public import K3HermanRings.Numerals
public import K3HermanRings.Triple.Kernel
import Mathlib.Tactic

/-! # Rank tests for the three-factor and four-factor charts -/

@[expose] public noncomputable section

open scoped K3HermanRings.Numerals

namespace K3HermanRings.Triple

open Projective Model Penteract Cover Geometry Set Filter Metric
open scoped Topology Real

variable {s : Param}

/-- The fourth input coordinate (the second entry of z.1) is ignored. -/
def equation (s : Param) (F : Frame) (z : Four) :=
  eqn s (F.one.lift z.1 0) (F.two.lift z.2)

def SmoothThree (s : Param) :=
  ∀ F : Frame, equation s F 0 = 0 → fderiv ℂ (equation s F) 0 ≠ 0

def SmoothFour (s : Param) :=
  ∀ F : Frame, F.sectionAt s 0 = 0 → Function.Surjective (F.J s 0)

def SmoothModels (s : Param) :=
  ∀ σ : Equiv.Perm Slot, SmoothThree (relabel s σ) ∧ SmoothFour (relabel s σ)

def column (s : Param) (F : Frame) (w : Vec) (z : Four) :=
  Cover.pencil s (F.two.lift z.2) (F.one.lift z.1 0) w

variable (s : Param) (F : Frame)

theorem column_diff (w : Vec) : Differentiable ℂ (column s F w) := by
  have hd (k : Digit) : Differentiable ℂ (column s F (basis k)) := by
    refine differentiable_pi.mpr fun i => ?_
    have h := (columns_poly s k i).diff.comp F.lift_diff
    simp only [Function.comp_def,Frame.lift] at h
    exact h
  have he : column s F w = w 0 • column s F (basis 0) + w 1 • column s F (basis 1) :=
    funext fun _ => (pencil_bilinear s _).columns _ _
  rw [he]
  exact ((hd _).const_smul _).add ((hd _).const_smul _)

theorem equation_diff : Differentiable ℂ (equation s F) := by
  change Differentiable ℂ (fun z => det (column s F (basis 0) z) (column s F (basis 1) z))
  have := column_diff s F
  unfold det
  fun_prop

theorem det_at_zero {a b : Four → Vec} (ha : Differentiable ℂ a) (hb : Differentiable ℂ b)
    (he : a 0 = 0) (u : Four) :
    fderiv ℂ (fun z => det (a z) (b z)) 0 u = det (fderiv ℂ a 0 u) (b 0) := by
  have h₁ (i) := differentiable_pi.mp ha i 0
  have h₂ (i) := differentiable_pi.mp hb i 0
  unfold det
  rw [fderiv_fun_sub ((h₁ 0).fun_mul (h₂ 1)) ((h₁ 1).fun_mul (h₂ 0)),
    fderiv_fun_mul (h₁ 0) (h₂ 1),fderiv_fun_mul (h₁ 1) (h₂ 0),
    fderiv_apply (ha 0),fderiv_apply (ha 0),he]
  simp [mul_comm]

theorem rank_zero (he : ∀ w, Cover.pencil s F.two.x (F.one.x 0) w = 0) :
    equation s F 0 = 0 ∧ fderiv ℂ (equation s F) 0 = 0 := by
  have hc (w) : column s F w 0 = 0 := by simp [column,he]
  change det (column s F (basis 0) 0) (column s F (basis 1) 0) = 0 ∧
    fderiv ℂ (fun z => det (column s F (basis 0) z) (column s F (basis 1) z)) 0 = 0
  refine ⟨by rw [hc,det_zero_left],ContinuousLinearMap.ext fun u => ?_⟩
  rw [det_at_zero (column_diff s F _) (column_diff s F _) (hc _) u,hc,det_zero_right]
  rfl

end K3HermanRings.Triple
end
