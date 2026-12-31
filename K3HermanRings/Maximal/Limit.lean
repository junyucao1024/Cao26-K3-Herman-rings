/-
Parts adapted from TauCeti.Dynamics.Ergodic.MeasureEntropy.Pressure.Upper.
Copyright (c) 2026 The Tau Ceti contributors. Apache 2.0.
Modified for varying diffuse laws and restricted block lengths.
-/
module

public import K3HermanRings.Maximal.Labels
public import TauCeti.Dynamics.Ergodic.InvariantProbabilities
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.WeakConvergence
public import TauCeti.InformationTheory.LabelEntropy.WeakConvergence
public import TauCeti.MeasureTheory.Measure.SmallPartition
public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic

/-! # Misiurewicz's finite-block estimate along a filter -/

@[expose] public noncomputable section

namespace K3HermanRings.Maximal

open Set Filter Function MeasureTheory TauCeti Orbit Dynamics
open scoped Topology ENNReal

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {T : X → X} {σ : ℕ → Measure X} [∀ n, IsProbabilityMeasure (σ n)]
  {F : Filter ℕ} {ν : ProbabilityMeasure X}

omit [CompactSpace X] in
def averages (hT : Continuous T) (σ : ℕ → Measure X) [∀ n, IsProbabilityMeasure (σ n)]
    (n : ℕ) : ProbabilityMeasure X :=
  ⟨measureOrbitAverage T (σ n) (n+1),
    isProbabilityMeasure_measureOrbitAverage hT.measurable (σ n) (Nat.succ_ne_zero n)⟩

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem normalize {C R : ℝ} {k : ℕ} (hC : 0 < C) (hR : 0 < R) (hk : 0 < k) (n : ℕ) :
    Real.log R / k - (Real.log R / k + Real.log C) / ((k*n+1:ℕ):ℝ) =
      -Real.log (C / R^n) / ((k*n+1:ℕ):ℝ) := by
  rw [Real.log_div hC.ne' (pow_pos hR n).ne',Real.log_pow]
  push_cast
  field_simp
  ring

theorem limit_bound (hT : Continuous T) (hF : F ≤ atTop)
    (hν : MapClusterPt ν F (averages hT σ)) {C R η : ℝ} {k : ℕ}
    (hC : 0 < C) (hR : 0 < R) (hη : 0 < η) (hk : 0 < k)
    (hd : ∀ᶠ n in F, k ∣ n)
    (hs : ∀ n x, (σ (k*n)).real (bowen T η (k*n+1) x) ≤ C / R^n) :
    ((Real.log R / (k:ℝ) : ℝ) : EReal) ≤ (measureEntropy (ν : Measure X) T : EReal) := by
  have hinv : ν ∈ invariantProbabilities T :=
    mem_invariantProbabilities_of_mapClusterPt_measureOrbitAverage hT hF
      (μ := fun n => ⟨σ n,inferInstance⟩) hν
  obtain ⟨m,a,ha,hdiam,hnull⟩ := (ν : Measure X).exists_partition_diam_lt_null_frontier hη
  let L := comap (averages hT σ) (𝓝 ν) ⊓ F
  have hL : L.NeBot := by
    unfold L
    rw [← Filter.map_neBot_iff (f := averages hT σ), Filter.push_pull']
    exact hν
  have hLF : L ≤ F := inf_le_right
  have ht : L ≤ atTop := hLF.trans hF
  have hlim : Tendsto (averages hT σ) L (𝓝 ν) := tendsto_iff_comap.mpr inf_le_left
  apply rate_le ha
  intro q hq
  have hH := tendsto_labelEntropy_of_null_frontier hlim (iteratedPartitionLabel T a q)
    (null_frontier_preimage_iteratedPartitionLabel hT (mem_invariantProbabilities.mp hinv) hnull)
  let r := Real.log R / k
  have he (c : ℝ) : Tendsto (fun n : ℕ => c / ((n+1:ℕ):ℝ)) L (𝓝 0) :=
    ((tendsto_const_div_atTop_nhds_zero_nat c).comp (tendsto_add_atTop_nat 1)).mono_left ht
  have hl := (he (r + Real.log C)).const_sub r
  have hu := (hH.div_const (q:ℝ)).add (he (q * Real.log m))
  rw [sub_zero] at hl
  rw [add_zero] at hu
  apply le_of_tendsto_of_tendsto hl hu
  filter_upwards [hLF hd] with n hn
  obtain ⟨j,rfl⟩ := hn
  refine le_trans ?_ (block_inequality (μ := σ (k*j)) hT.measurable ha (Nat.succ_pos _) hq)
  dsimp only [r]
  rw [normalize hC hR hk]
  exact div_le_div_of_nonneg_right (itinerary hT ha hdiam (by positivity) (hs j)) (by positivity)

end K3HermanRings.Maximal
end
