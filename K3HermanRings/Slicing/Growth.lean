module

public import K3HermanRings.Slicing.Cover
public import Mathlib.Data.EReal.Inv
import Mathlib.Tactic

/-! # A lower bound on entropy from degree estimates at multiples of one block -/

public noncomputable section

namespace K3HermanRings.Slicing

open Metric Filter Set Reparam MeasureTheory Projective Geometry Intersection Pencil
  Penteract Deck K3HermanRings.Lattice Orbit Dynamics ExpGrowth
open scoped Topology Real ENNReal

theorem lower_growth {u : ℕ → ℝ≥0∞} {C R : ℝ} {k : ℕ}
    (hm : Monotone u) (hc : 0 < C) (hr : 0 < R) (hk : 0 < k)
    (he : ∀ n : ℕ, ENNReal.ofReal (C * R^n) ≤ u (k*n+1)) :
    ((Real.log R / (k:ℝ) : ℝ) : EReal) ≤ expGrowthSup u := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [EReal.coe_div,EReal.div_le_iff_le_mul (by positivity) (EReal.coe_ne_top _),
    EReal.coe_natCast,← hm.expGrowthSup_comp_mul hk.ne',← ENNReal.log_ofReal_of_pos hr,
    ← expGrowthSup_pow]
  apply expGrowthSup_of_eventually_ge (b := ENNReal.ofReal (C/R))
    (ENNReal.ofReal_ne_zero_iff.mpr (div_pos hc hr))
  filter_upwards [eventually_gt_atTop 0] with n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [← ENNReal.ofReal_pow hr.le,← ENNReal.ofReal_mul (div_pos hc hr).le,
      show C / R * R^(n+1) = C * R^n by rw [pow_succ]; field_simp]
    apply (he n).trans
    apply hm
    rw [Nat.mul_succ]
    omega

theorem cover_lower {X : Type} [MetricSpace X] [CompactSpace X] {F : X → X}
    (hf : Continuous F) {k : ℕ} (hk : 0 < k)
    {A B D η : ℝ} (ha : 0 < A) (hb : 0 < B) (hd : 0 < D) (hη : 0 < η)
    (he : ∀ (n : ℕ) (S : Finset X), IsDynCoverOf F univ (relation X η) (k*n+1) S →
      A * growth^(k*n) ≤ B * D^n * (S.card:ℝ)) :
    ((Real.log (growth^k / D) / (k:ℝ) : ℝ) : EReal) ≤ coverEntropy F univ := by
  have hU : relation X η ∈ uniformity X := dist_mem_uniformity hη
  have hp := pos
  apply le_trans _ (coverEntropyEntourage_le_coverEntropy F univ hU)
  apply lower_growth (ENat.toENNReal_mono.comp (coverMincard_monotone_time _ _ _))
    (div_pos ha hb) (by positivity) hk
  intro n
  obtain ⟨S,hS,hc⟩ := (coverMincard_finite_iff _ _ _ _).mp
    (coverMincard_finite_of_isCompact_uniformContinuous isCompact_univ
      (CompactSpace.uniformContinuous_of_continuous hf) hU (k*n+1))
  rw [Function.comp_apply,← hc,ENat.toENNReal_coe,← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  rw [div_pow,div_mul_div_comm,← pow_mul,div_le_iff₀ (by positivity),mul_comm (S.card:ℝ)]
  exact he n S hS

theorem scaled {s : Param} (h : Good s) {L : ℝ} (hl : Orbit.Bound (T h) L)
    {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    ((Real.log (growth^(d*m) / cost d m L) / ((d*m:ℕ):ℝ) : ℝ) : EReal) ≤
      coverEntropy (T h) univ := by
  obtain ⟨δ,ε,blk⟩ := block hl hd m
  obtain ⟨η,hη,he⟩ := degree_cover blk
  exact cover_lower (T h).continuous (Nat.mul_pos hd hm)
    (by positivity : 0 < 12*π^2) (mul_pos (by norm_num : (0:ℝ) < 16) (localCost_pos d blk.scale))
    (cost_pos hl.large d m) hη he

end K3HermanRings.Slicing
end
