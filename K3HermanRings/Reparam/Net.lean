module

public import K3HermanRings.Reparam.Roots
public import TauCeti.MeasureTheory.Covering.PackingNumber
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-! # A quadratic bound for covering the source disk -/

public noncomputable section

namespace K3HermanRings.Reparam

open Metric Set MeasureTheory
open scoped NNReal ENNReal Real

theorem plane_net {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ S : Finset ℂ, (S : Set ℂ) ⊆ closedBall 0 1 ∧ (S.card : ℝ) * r^2 ≤ 16 ∧
      ∀ z ∈ closedBall (0:ℂ) 1, ∃ x ∈ S, z ∈ closedBall x r := by
  let m := volume (closedBall (0:ℂ) (r/2))
  have hm : ∀ x ∈ closedBall (0:ℂ) 1, m ≤ volume (closedBall x (r/2)) := by
    intro x _
    simp [m,Complex.volume_closedBall]
  have hm' : m ≠ 0 := (measure_closedBall_pos volume _ (by positivity)).ne'
  have hT : volume (cthickening (r/2) (closedBall (0:ℂ) 1)) ≠ ⊤ := by
    rw [cthickening_closedBall (by positivity) zero_le_one]
    exact measure_closedBall_lt_top.ne
  obtain ⟨S,hS,hc,_,hb⟩ :=
    TauCeti.exists_finset_isCover_pairwiseDisjoint_closedBall (ε := ⟨r,hr.le⟩) hm hm' hT
  refine ⟨S,hS,?_,fun z hz => ?_⟩
  have hh := ENNReal.toReal_mono hT hb
  simp only [m,cthickening_closedBall (show 0 ≤ r/2 by positivity) zero_le_one,
    Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (show 0 ≤ r/2 by positivity),
    ENNReal.toReal_ofReal (show 0 ≤ r/2 + 1 by positivity),ENNReal.coe_toReal] at hh
  have hπ : (0:ℝ) < (NNReal.pi : ℝ) := by exact Real.pi_pos
  rw [← mul_assoc] at hh
  have he := le_of_mul_le_mul_right hh hπ
  nlinarith [pow_le_pow_left₀ (show 0 ≤ r/2+1 by positivity)
    (show r/2+1 ≤ 2 by linarith) 2]
  obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp (isCover_iff_subset_iUnion_closedBall.mp hc hz)
  exact ⟨x,hx,hy⟩

end K3HermanRings.Reparam
end
