/-
Parts adapted from TauCeti.Dynamics.Ergodic.MeasureEntropy.Pressure.Upper.
Copyright (c) 2026 The Tau Ceti contributors. Apache 2.0.
Modified for the mixed-degree laws and zero potential.
-/
module

public import K3HermanRings.Maximal.Laws
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.FiniteBlock
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.FinitePartition
public import TauCeti.InformationTheory.PartitionEntropy.Finite
import TauCeti.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! # Entropy of an itinerary under a diffuse law -/

public noncomputable section

namespace K3HermanRings.Maximal

open Set Filter MeasureTheory TauCeti Orbit Dynamics
open scoped Topology ENNReal

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : X → X} {m n : ℕ} {a : X → Fin m}

theorem labels {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {b : X → ι} (hb : Measurable b) {B : ℝ} (hB : ∀ i, μ.real (b ⁻¹' {i}) ≤ B) :
    -Real.log B ≤ labelEntropy μ b := by
  rw [labelEntropy_def]
  have hs := sum_measureReal_preimage_singleton_eq_one (μ := μ) (X := b)
    (fun i => hb (measurableSet_singleton i))
  calc
    _ = ∑ i, μ.real (b ⁻¹' {i}) * (-Real.log B) := by rw [← Finset.sum_mul,hs,one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rcases (measureReal_nonneg (μ := μ) (s := b ⁻¹' {i})).eq_or_lt with he|hp
      · simp [he.symm]
      · rw [Real.negMulLog,neg_mul,mul_neg]
        exact neg_le_neg (mul_le_mul_of_nonneg_left (Real.log_le_log hp (hB i)) hp.le)

theorem rate_le {r : ℝ} (ha : Measurable a)
    (hr : ∀ q : ℕ, 0 < q → r ≤ labelEntropy μ (iteratedPartitionLabel T a q) / q) :
    (r : EReal) ≤ (measureEntropy μ T : EReal) := by
  have he : ENNReal.ofReal r ≤ partitionEntropyRate μ T a := by
    apply le_partitionEntropyRate_iff.mpr
    intro q hq
    rw [countablePartitionEntropy_eq_ofReal_labelEntropy,
      ← ENNReal.ofReal_natCast q,← ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hq)]
    exact ENNReal.ofReal_le_ofReal (hr q hq)
  have hh := he.trans (partitionEntropyRate_le_measureEntropy_of_finite T ha)
  apply le_trans _ (show (ENNReal.ofReal r : EReal) ≤ _ from by exact_mod_cast hh)
  rw [EReal.coe_ennreal_ofReal]
  exact EReal.coe_le_coe_iff.mpr (le_max_left _ _)

theorem block_inequality (ht : Measurable T) (ha : Measurable a) (hn : 0 < n) {q : ℕ}
    (hq : 0 < q) :
    labelEntropy μ (iteratedPartitionLabel T a n) / n ≤
      labelEntropy (measureOrbitAverage T μ n) (iteratedPartitionLabel T a q) / q +
      q * Real.log m / n := by
  have hh := mul_labelEntropy_iteratedPartitionLabel_le_measureOrbitAverage (μ := μ) ht ha hn q
  rw [Fintype.card_fin] at hh
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  field_simp
  linarith

variable [MetricSpace X] [CompactSpace X] [BorelSpace X]

theorem itinerary (ht : Continuous T) (ha : Measurable a) {η B : ℝ}
    (hd : ∀ i, Metric.diam (a ⁻¹' {i}) < η) (hB : 0 < B)
    (h : ∀ x, μ.real (bowen T η n x) ≤ B) :
    -Real.log B ≤ labelEntropy μ (iteratedPartitionLabel T a n) := by
  apply labels (measurable_iteratedPartitionLabel ht.measurable ha n)
  intro i
  rcases ((iteratedPartitionLabel T a n) ⁻¹' {i}).eq_empty_or_nonempty with he|hne
  · rw [he,measureReal_empty]; exact hB.le
  obtain ⟨x,hx⟩ := hne
  apply le_trans _ (h x)
  refine measureReal_mono ?_
  intro y hy k hk
  have he : iteratedPartitionLabel T a n y = iteratedPartitionLabel T a n x :=
    Eq.trans (show _ = i from hy) (show _ = i from hx).symm
  have he' := congrFun he ⟨k,hk⟩
  rw [iteratedPartitionLabel_apply,iteratedPartitionLabel_apply] at he'
  apply lt_of_le_of_lt _ (hd (a (T^[k] x)))
  exact Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ _)) he' rfl

end K3HermanRings.Maximal
end
