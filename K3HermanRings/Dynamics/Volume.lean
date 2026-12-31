module

public import K3HermanRings.Dynamics.Orbits
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic

/-!
# The volume obstruction

Only strict positivity on nonempty open sets and normalization are
needed here. The conclusion holds for every probability with full support.
-/

@[expose] public noncomputable section

namespace K3HermanRings

open MeasureTheory Set Filter

instance measurableLine : MeasurableSpace PLine := borel _
instance borelLine : BorelSpace PLine := ⟨rfl⟩

theorem strict_prob {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {U V : Set X} (hu : IsOpen U) (hv : IsOpen V) (hne : U.Nonempty) (hne' : V.Nonempty)
    (h : Disjoint U V) : 0 < μ U ∧ μ U < 1 := by
  refine ⟨hu.measure_pos μ hne,lt_of_le_of_ne prob_le_one fun he => ?_⟩
  have hz := (prob_compl_eq_zero_iff hu.measurableSet).mpr he
  exact (hv.measure_pos μ hne').ne' (measure_mono_null (show V ⊆ Uᶜ from fun _ h' => disjoint_left.mp h.symm h') hz)

namespace Realization

variable (R : Realization) (μ : Measure (Surface R.s)) [IsProbabilityMeasure μ]
  [μ.IsOpenPosMeasure]

theorem positive_volumes : (0 < μ R.W₀ ∧ μ R.W₀ < 1) ∧ (0 < μ R.W₁ ∧ μ R.W₁ < 1) :=
  ⟨strict_prob μ R.open₀ R.open₁ R.conn₀.nonempty R.conn₁.nonempty R.disjoint,
   strict_prob μ R.open₁ R.open₀ R.conn₁.nonempty R.conn₀.nonempty R.disjoint.symm⟩

theorem not_preErgodic : ¬ PreErgodic R.action μ := by
  intro h
  have hn := (R.positive_volumes μ).1
  exact (h.prob_eq_zero_or_one R.open₀.measurableSet.nullMeasurableSet
    (by rw [R.invariant₀])).elim hn.1.ne' hn.2.ne

theorem not_ergodic : ¬ Ergodic R.action μ := fun h => R.not_preErgodic μ h.toPreErgodic

end Realization
end K3HermanRings
end
