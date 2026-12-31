module

public import K3HermanRings.Maximal.Limit
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Goodwyn
import Mathlib.Tactic

/-!
# A maximizing probability on each of the complex surfaces

Use factorial times to have divisibility by each fixed block length
along one and the same sequence of laws. Every weak cluster point
of the averaged laws along these times realizes the entropy.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Maximal

open Set Filter MeasureTheory Penteract Deck TauCeti K3HermanRings.Lattice
  Reparam Slicing Dynamics Projective
open scoped Topology

def times := Filter.map Nat.factorial atTop

instance : times.NeBot := by unfold times; infer_instance

theorem times_top : times ≤ atTop := by
  change Tendsto Nat.factorial atTop atTop
  exact tendsto_atTop_mono Nat.self_le_factorial tendsto_id

theorem divisible {k : ℕ} (hk : 0 < k) : ∀ᶠ n in times, k ∣ n :=
  eventually_map.mpr ((eventually_ge_atTop k).mono fun _ h => Nat.dvd_factorial hk h)

variable {s : Param} (h : Good s) {L : ℝ} {ν : ProbabilityMeasure (Surface s)}

def Limits (h : Good s) (ν : ProbabilityMeasure (Surface s)) :=
  MapClusterPt ν times (averages (T h).continuous (laws h))

theorem exists_limit : ∃ ν, Limits h ν := by
  obtain ⟨ν,_,hv⟩ := isCompact_univ.exists_mapClusterPt
    (f := times) (u := averages (T h).continuous (laws h))
    (by rw [principal_univ]; exact le_top)
  exact ⟨ν,hv⟩

variable {h}

theorem Limits.invariant (hv : Limits h ν) : ν ∈ invariantProbabilities (T h) :=
  mem_invariantProbabilities_of_mapClusterPt_measureOrbitAverage (T h).continuous times_top
    (μ := fun n => ⟨laws h n,inferInstance⟩) hv

theorem Limits.scaled (hv : Limits h ν) (hl : Orbit.Bound (T h) L) {d m : ℕ}
    (hd : 0 < d) (hm : 0 < m) :
    ((Real.log growth - 2 * Real.log L / d - (Real.log (fixed d) / d) / m : ℝ) : EReal) ≤
      (measureEntropy (ν : Measure (Surface s)) (T h) : EReal) := by
  obtain ⟨δ,ε,blk⟩ := block hl hd m
  obtain ⟨C,hC,η,hη,he⟩ := small_balls h blk
  rw [← log_formula hl.large hd hm]
  exact limit_bound (T h).continuous times_top (σ := laws h) hv hC
    (div_pos (pow_pos pos _) (cost_pos hl.large _ _)) hη
    (Nat.mul_pos hd hm) (divisible (Nat.mul_pos hd hm)) he

theorem Limits.maximizes (hv : Limits h ν) : IsMeasureOfMaximalEntropy (T h) ν := by
  have hn := hv.invariant
  refine IsMeasureOfMaximalEntropy.of_mem_invariantProbabilities hn (le_antisymm
    (measureEntropy_le_coverEntropy (mem_invariantProbabilities.mp hn) (T h).continuous) ?_)
  rw [complex_entropy]
  obtain ⟨L,hl⟩ := Orbit.uniform h (T_regular h)
  have ht (b c : ℝ) : Tendsto (fun n : ℕ => ((b - c / n : ℝ) : EReal)) atTop (𝓝 (b:EReal)) :=
    EReal.tendsto_coe.mpr (by simpa using (tendsto_const_div_atTop_nhds_zero_nat c).const_sub b)
  apply le_of_tendsto (ht (Real.log growth) (2 * Real.log L))
  filter_upwards [eventually_gt_atTop 0] with d hd
  apply le_of_tendsto (ht _ (Real.log (fixed d) / d))
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact hv.scaled hl hd hm

theorem exists_maximizer (h : Good s) :
    ∃ ν : ProbabilityMeasure (Surface s), IsMeasureOfMaximalEntropy (T h) ν := by
  obtain ⟨ν,hν⟩ := exists_limit h
  exact ⟨ν,hν.maximizes⟩

end K3HermanRings.Maximal
end
