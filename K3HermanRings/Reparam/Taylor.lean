module

public import K3HermanRings.Reparam.Cells
public import TauCeti.Analysis.Complex.PowerSeries.TaylorRemainder
import Mathlib.Tactic

/-! # Polynomial approximation on small disks -/

@[expose] public noncomputable section

namespace K3HermanRings.Reparam

open Polynomial Metric Set K3HermanRings.Lattice
open scoped NNReal Topology

def approx (p : FormalMultilinearSeries ℂ ℂ ℂ) (x : ℂ) (d : ℕ) :=
  ∑ i ∈ Finset.range d, C (p.coeff i) * (X - C x)^i

theorem degree_approx (p : FormalMultilinearSeries ℂ ℂ ℂ) (x : ℂ) (d : ℕ) :
    (approx p x d).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans (by simpa using (Finset.mem_range.mp hi).le)

theorem eval_approx (p : FormalMultilinearSeries ℂ ℂ ℂ) (x z : ℂ) (d : ℕ) :
    (approx p x d).eval z = p.partialSum d (z - x) := by
  simp [approx,eval_finsetSum,FormalMultilinearSeries.partialSum,mul_comm]

variable {L δ : ℝ} {d m : ℕ}

def factor (d : ℕ) := 8 * (1 + (d:ℝ)) * allowance d

def mesh (d m : ℕ) (L : ℝ) := (factor d * L^m)⁻¹

theorem factor_lb (d) : 8 ≤ factor d := by
  have ha := allowance_pos d
  unfold factor
  exact le_trans (by norm_num : (8:ℝ) ≤ 8 * (1+(d:ℝ)))
    (le_mul_of_one_le_right (by positivity) ha.le)

theorem mesh_pos (hL : 1 ≤ L) (d m : ℕ) : 0 < mesh d m L := by
  have hf : 0 < factor d := lt_of_lt_of_le (by norm_num) (factor_lb _)
  unfold mesh
  positivity

theorem mesh_small (hL : 1 ≤ L) (d m : ℕ) : 4 * mesh d m L < 1 := by
  have he : 4 < factor d * L^m := lt_of_lt_of_le (lt_of_lt_of_le (by norm_num) (factor_lb d))
    (le_mul_of_one_le_right (by linarith [factor_lb d]) (one_le_pow₀ hL))
  rw [mesh,← div_eq_mul_inv,div_lt_one (by linarith)]
  exact he

theorem error_bound (hL : 1 ≤ L) (hd : 0 < d) (hδ : 0 < δ) (m : ℕ) :
    (1 + (d:ℝ)) * (allowance d * L^(d*m) * δ) * (4 * mesh d m L)^d ≤ δ := by
  let A := (1 + (d:ℝ)) * allowance d
  have ha : 1 ≤ A := one_le_mul_of_one_le_of_one_le (by simp) (allowance_pos d).le
  have hh : A ≤ (2*A)^d := (show A ≤ 2*A by linarith).trans
    (le_self_pow₀ (by linarith : 1 ≤ 2*A) hd.ne')
  have he : 4 * mesh d m L = (2 * A * L^m)⁻¹ := by
    have h := allowance_pos d
    unfold mesh factor A
    field_simp
    ring
  rw [he,inv_pow,mul_pow,← pow_mul,mul_comm m d,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  calc
    _ = δ * (A * L^(d*m)) := by unfold A; ring
    _ ≤ _ := by gcongr

theorem one_polynomial {f : ℂ → ℂ} (hL : 1 ≤ L) (hd : 0 < d) (hδ : 0 < δ)
    (hf : AnalyticOnNhd ℂ f unit.outer)
    (hb : ∀ z ∈ unit.outer, ‖f z‖ ≤ allowance d * L^(d*m) * δ)
    {x : ℂ} (hx : x ∈ unit.inner) :
    ∃ P : ℂ[X], P.natDegree ≤ d ∧ ∀ z ∈ closedBall x (4 * mesh d m L),
      ‖f z - P.eval z‖ ≤ δ := by
  have hsub : closedBall x (↑(1:ℝ≥0) : ℝ) ⊆ unit.outer := by
    intro z hz
    change dist x (0:ℂ) ≤ 1 at hx
    change dist z x ≤ 1 at hz
    change dist z (0:ℂ) ≤ 2 * 1
    linarith [dist_triangle z x 0]
  have h := (hf.differentiableOn.mono hsub).hasFPowerSeriesOnBall (R := 1) one_pos
  refine ⟨_,degree_approx (cauchyPowerSeries f x (↑(1:ℝ≥0) : ℝ)) x d,?_⟩
  intro z hz
  rw [mem_closedBall,dist_eq_norm] at hz
  have hh := h.norm_add_sub_partialSum_le (fun y hy => hb _ (hsub (ball_subset_closedBall hy))) d
    (show ‖z-x‖ < (↑(1:ℝ≥0) : ℝ) from hz.trans_lt (mesh_small hL d m))
  rw [add_sub_cancel,NNReal.coe_one,div_one] at hh
  rw [eval_approx,NNReal.coe_one]
  have := allowance_pos d
  exact hh.trans (le_trans (by gcongr) (error_bound hL hd hδ m))

end K3HermanRings.Reparam
end
