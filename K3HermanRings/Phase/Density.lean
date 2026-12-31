module

public import K3HermanRings.Phase.Basic
public import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.Tactic

/-!
# Full Haar measure for the fixed exponent three

A nonzero integer character pushes normalized Haar measure to the
uniform measure on the circle. A single convergent lattice sum controls
the measure excluded by all the characters at once.
-/

public noncomputable section

namespace K3HermanRings

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

private def dotHom (k : Mode) : TwoTorus →+ AddCircle (1 : ℝ) where
  toFun := dotMod k
  map_zero' := by simp [dotMod]
  map_add' x y := by simp [dotMod, smul_add, Finset.sum_add_distrib]

theorem dotMod_surjective {k : Mode} (hk : k ≠ 0) : Function.Surjective (dotMod k) := by
  obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
    by_contra! hn
    exact hk (funext hn)
  intro y
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) y
  refine ⟨tor (Pi.single j (t / k j)), ?_⟩
  rw [dotMod_tor]
  congr 1
  simp [pairing, Pi.single_apply, mul_ite]
  field_simp

theorem dotMod_preserves {k : Mode} (hk : k ≠ 0) :
    MeasurePreserving (dotMod k) volume volume := by
  refine AddMonoidHom.measurePreserving (f := dotHom k) ?_ (dotMod_surjective hk) ?_
  · change Continuous (dotMod k)
    unfold dotMod
    fun_prop
  · rw [volume_pi, Measure.pi_univ]
    simp [AddCircle.measure_univ]

private abbrev Freq := {k : Mode // k ≠ 0}

private theorem lattice_sum : Summable fun k : Freq => (‖k.val‖ ^ 3)⁻¹ := by
  have h := (EisensteinSeries.summable_one_div_norm_rpow (k := 3) (by norm_num)).subtype
    (fun k => k ≠ 0)
  exact h.congr fun k => by
    simp only [Function.comp_apply, Real.rpow_neg (norm_nonneg _)]
    norm_cast

theorem bad_measure (γ : ℝ) (hγ : 0 ≤ γ) :
    volume {x : TwoTorus | ¬ torusDC γ x} ≤
      ENNReal.ofReal (2 * γ * ∑' k : {k : Mode // k ≠ 0}, (‖k.val‖ ^ 3)⁻¹) := by
  let bad (k : Freq) := dotMod k.val ⁻¹' closedBall 0 (γ / ‖k.val‖ ^ 3)
  have hsub : {x : TwoTorus | ¬ torusDC γ x} ⊆ ⋃ k : Freq, bad k := by
    intro x hx
    simp only [mem_ofPred_eq, torusDC, not_forall, not_le] at hx
    obtain ⟨k, hk, hlt⟩ := hx
    exact mem_iUnion.mpr ⟨⟨k,hk⟩, by simpa [bad] using hlt.le⟩
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (by intros; positivity)
    (lattice_sum.mul_left (2 * γ))]
  refine tsum_le_tsum fun k => ?_
  dsimp only [bad]
  rw [(dotMod_preserves k.property).measure_preimage measurableSet_closedBall.nullMeasurableSet,
    AddCircle.volume_closedBall]
  exact ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (by rw [div_eq_mul_inv, mul_assoc]))

/-- Lemma on the Diophantine choice in the smoothing argument. -/
theorem torusDC_ae : ∀ᵐ x : TwoTorus, ∃ γ : ℝ, 0 < γ ∧ torusDC γ x := by
  rw [ae_iff, ← nonpos_iff_eq_zero]
  let S := ∑' k : Freq, (‖k.val‖ ^ 3)⁻¹
  have ht : Tendsto (fun γ : ℝ => ENNReal.ofReal (2 * γ * S)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ENNReal.tendsto_ofReal
      ((continuousAt_const.mul (continuousAt_id (x := (0 : ℝ)))).mul
        (continuousAt_const (y := S)) : ContinuousAt (fun γ : ℝ => 2 * γ * S) 0)).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  have hp : 0 < γ := hγ
  refine (measure_mono ?_).trans (bad_measure γ hp.le)
  exact fun _ hx h => hx ⟨γ, hp, h⟩

/-- Every open set in the covering space contains an admissible frequency. -/
theorem choose_DC {U : Set Phase} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ a ∈ U, ∃ γ : ℝ, 0 < γ ∧ DC γ a := by
  by_contra! hn
  apply (isOpenMap_tor U ho).measure_pos volume (hne.image tor) |>.ne'
  apply measure_mono_null _ (ae_iff.mp torusDC_ae)
  rintro _ ⟨a,ha,rfl⟩ ⟨γ,hγ,h⟩
  exact hn a ha γ hγ h

end K3HermanRings
end
