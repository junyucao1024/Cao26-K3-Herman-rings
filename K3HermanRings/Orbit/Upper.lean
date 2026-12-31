module

public import K3HermanRings.Orbit.Packing
import Mathlib.Tactic

/-!
# The Gromov upper bound in complex dimension two

The polynomial losses in the local estimate and the sum over
pairs of times disappear at exponential scale.
-/

public noncomputable section

namespace K3HermanRings.Orbit

open Filter Dynamics ExpGrowth Projective Penteract K3HermanRings.Lattice Deck
open scoped Real ENNReal Topology

theorem polynomial_loss {u : ℕ → ℝ≥0∞} {C : ℝ} (hc : 0 < C)
    {d : ℕ} (h : ∀ᶠ n : ℕ in atTop, u n ≤ ENNReal.ofReal (C * (n:ℝ)^d * growth^n)) :
    expGrowthSup u ≤ (Real.log growth : EReal) := by
  have ht : Tendsto (fun t : ℝ => (Real.log t : EReal)) (𝓝[>] growth)
      (𝓝 (Real.log growth : EReal)) :=
    EReal.tendsto_coe.mpr ((Real.continuousAt_log pos.ne').tendsto.mono_left nhdsWithin_le_nhds)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t (ht' : growth < t)
  have hpos := pos.trans ht'
  have he := (tendsto_pow_const_mul_const_pow_of_lt_one d
    (div_pos pos hpos).le ((div_lt_one hpos).mpr ht')).eventually (eventually_lt_nhds one_pos)
  rw [← ENNReal.log_ofReal_of_pos hpos,← expGrowthSup_pow]
  refine expGrowthSup_le_of_eventually_le (b := ENNReal.ofReal C) ENNReal.ofReal_ne_top ?_
  filter_upwards [h,he] with n hn hle
  apply hn.trans
  rw [← ENNReal.ofReal_pow hpos.le,← ENNReal.ofReal_mul hc.le]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc]
  rw [div_pow,← mul_div_assoc,div_lt_one (pow_pos hpos _)] at hle
  exact mul_le_mul_of_nonneg_left hle.le hc.le

theorem entropy_upper {s : Param} (h : Good s) :
    coverEntropy (T h) Set.univ ≤ (Real.log growth : EReal) := by
  rw [coverEntropy_eq_iSup_basis_netEntropyEntourage Metric.uniformity_basis_dist]
  refine iSup₂_le fun ε he => ?_
  obtain ⟨C,hc,hn⟩ := net_bound h he
  exact polynomial_loss (d := 4) hc ((eventually_gt_atTop 0).mono fun n hp =>
    net_enat (hn n hp))

end K3HermanRings.Orbit
end
