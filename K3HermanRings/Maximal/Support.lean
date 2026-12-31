module

public import K3HermanRings.Maximal.Existence
import Mathlib.Tactic

/-! # Maximal entropy and canonical probability have different supports -/

public noncomputable section

namespace K3HermanRings.Realization

open MeasureTheory Set TauCeti Projective Volume

variable (R : Realization)

theorem maximal_exists :
    ∃ ν : ProbabilityMeasure (Surface R.s), IsMeasureOfMaximalEntropy R.action ν :=
  Maximal.exists_maximizer R.good

theorem support {ν : ProbabilityMeasure (Surface R.s)}
    (hν : IsMeasureOfMaximalEntropy R.action ν) :
    probability R.good (ν : Measure (Surface R.s)).support < 1 ∧
    0 < probability R.good (ν : Measure (Surface R.s)).supportᶜ := by
  have h := ((maximizing_disjoint R.good hν).mono_right R.domains_fatou).mono_right
    (subset_union_left (t := R.W₁))
  have hp := R.canonical_volume.2.1.1
  refine ⟨(measure_mono (show (ν : Measure (Surface R.s)).support ⊆ R.W₀ᶜ from fun _ h' => disjoint_left.mp h h')).trans_lt ?_,
    hp.trans_le (measure_mono (fun _ h' => disjoint_left.mp h.symm h'))⟩
  simpa using prob_compl_lt_one_sub_of_lt_prob hp R.open₀.measurableSet

end K3HermanRings.Realization
end
