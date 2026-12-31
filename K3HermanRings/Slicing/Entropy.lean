module

public import K3HermanRings.Slicing.Growth
public import K3HermanRings.Dynamics.Maximal
import Mathlib.Tactic

/-!
# The entropy formula

First send the block parameter m to infinity with the degree d fixed,
then send d to infinity. This removes the reparametrization loss.
The two inequalities compute the entropy of the whole surface.
-/

public noncomputable section

namespace K3HermanRings

open Metric Filter Set Reparam MeasureTheory Projective Penteract Deck
  K3HermanRings.Lattice Orbit Dynamics TauCeti
open scoped Topology Real

namespace Slicing

theorem log_formula {L : ℝ} (hL : 1 ≤ L) {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    Real.log (growth^(d*m) / cost d m L) / ((d*m:ℕ):ℝ) =
      Real.log growth - 2 * Real.log L / d - (Real.log (fixed d) / d) / m := by
  have hp := pos
  have hf := fixed_pos d
  rw [cost,Real.log_div (by positivity) (by positivity),Real.log_mul hf.ne' (by positivity),
    Real.log_pow,Real.log_pow]
  push_cast
  field_simp
  ring

theorem constant_removed {s : Param} (h : Good s) {L : ℝ} (hl : Orbit.Bound (T h) L)
    {d : ℕ} (hd : 0 < d) :
    ((Real.log growth - 2 * Real.log L / d : ℝ) : EReal) ≤ coverEntropy (T h) univ := by
  let b := Real.log growth - 2 * Real.log L / d
  have ht : Tendsto (fun m : ℕ => b - (Real.log (fixed d) / d) / m) atTop (𝓝 b) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log (fixed d) / d)).const_sub b
  apply le_of_tendsto (EReal.tendsto_coe.mpr ht)
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact (congrArg Real.toEReal (log_formula hl.large hd hm)).symm.trans_le (scaled h hl hd hm)

theorem entropy_lower {s : Param} (h : Good s) :
    (Real.log growth : EReal) ≤ coverEntropy (T h) univ := by
  obtain ⟨L,hl⟩ := uniform h (T_regular h)
  have ht : Tendsto (fun d : ℕ => Real.log growth - (2 * Real.log L) / d)
      atTop (𝓝 (Real.log growth)) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.log L)).const_sub
      (Real.log growth)
  exact le_of_tendsto (EReal.tendsto_coe.mpr ht) ((eventually_gt_atTop 0).mono
    fun _ hd => constant_removed h hl hd)

end Slicing

theorem complex_entropy {s : Param} (h : Good s) :
    coverEntropy (T h) univ = (Real.log growth : EReal) :=
  le_antisymm (entropy_upper h) (Slicing.entropy_lower h)

theorem spectral_entropy {s : Param} (h : Good s) :
    coverEntropy (T h) univ = ENNReal.log (spectralRadius ℂ complexMatrix) := by
  rw [complex_entropy,radius,ENNReal.log_ofReal_of_pos pos]

theorem entropy_positive {s : Param} (h : Good s) :
    0 < coverEntropy (T h) univ := by
  rw [complex_entropy]
  exact_mod_cast Real.log_pos large

theorem maximizing_disjoint {s : Param} (h : Good s)
    {ν : ProbabilityMeasure (Surface s)} (hν : IsMeasureOfMaximalEntropy (T h) ν) :
    Disjoint (ν : Measure (Surface s)).support (fatou (T h)) :=
  maximal_support (entropy_positive h) (by rw [complex_entropy]; exact EReal.coe_lt_top _) hν

namespace Realization

variable (R : Realization)

theorem entropy : coverEntropy R.action univ = (Real.log (7 + 4 * √3) : EReal) :=
  complex_entropy R.good

theorem entropy_gap : coverEntropy R.action (realLocus R.s) < coverEntropy R.action univ := by
  rw [R.real_entropy]
  exact entropy_positive R.good

theorem maximal_avoids_real {ν : ProbabilityMeasure (Surface R.s)}
    (hν : IsMeasureOfMaximalEntropy R.action ν) :
    Disjoint (ν : Measure (Surface R.s)).support (realLocus R.s) :=
  (maximizing_disjoint R.good hν).mono_right R.real_fatou

end Realization

end K3HermanRings
end
