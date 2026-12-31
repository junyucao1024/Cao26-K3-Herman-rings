module

public import K3HermanRings.Reparam.Energy
import Mathlib.Tactic

/-! # From one-dimensional slice estimates to bidisc integrals -/

@[expose] public noncomputable section

namespace K3HermanRings.Slicing

open Metric Filter Set Calculus Reparam MeasureTheory
open scoped Real

def bi (r : ℝ) := closedBall (0 : CPhase) r
def slice (i : Digit) (w z : ℂ) := z • e i + w • e (i+1)

theorem coord (i : Digit) (w z : ℂ) : slice i w z i = z := by
  fin_cases i <;> norm_num [slice,e]

theorem coord' (i : Digit) (w z : ℂ) : slice i w z (i+1) = w := by
  fin_cases i <;> norm_num [slice,e]

theorem mem_bi {r : ℝ} (hr : 0 ≤ r) {x : CPhase} :
    x ∈ bi r ↔ ∀ i, ‖x i‖ ≤ r := by simp [bi,pi_norm_le_iff_of_nonneg hr]

theorem slice_mem (i : Digit) {w z : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    slice i w z ∈ bi r ↔ ‖w‖ ≤ r ∧ ‖z‖ ≤ r := by
  rw [mem_bi hr]
  constructor
  · intro h
    exact ⟨by simpa only [coord'] using h (i+1),by simpa only [coord] using h i⟩
  · rintro ⟨hw,hz⟩ j
    fin_cases i <;> fin_cases j <;> norm_num [slice,e] <;> assumption

theorem slice_hol (i : Digit) (w z : ℂ) : AnalyticAt ℂ (slice i w) z :=
  (analyticAt_id.smul analyticAt_const).add analyticAt_const

theorem slice_deriv (i : Digit) (w z : ℂ) : HasDerivAt (slice i w) (e i) z := by
  apply hasDerivAt_pi.mpr
  intro j
  have hh := ((hasDerivAt_id' z).mul_const (e i j)).add_const (w * e (i+1) j)
  rw [one_mul] at hh
  exact hh

theorem line_deriv {f : Scalar} {i : Digit} {w z : ℂ} (hf : AnalyticAt ℂ f (slice i w z)) :
    deriv (f ∘ slice i w) z = d f i (slice i w z) :=
  (hf.differentiableAt.hasFDerivAt.comp_hasDerivAt _ (slice_deriv _ _ _)).deriv

theorem fubini {f : Potential} (hf : Integrable f volume) (i : Digit) :
    ∫ x, f x = ∫ w, ∫ z, f (slice i w z) := by
  let φ := (MeasurableEquiv.finTwoArrow (α := ℂ)).symm
  have hp : MeasurePreserving φ (volume.prod volume) volume :=
    (volume_preserving_finTwoArrow ℂ).symm _
  have hi : Integrable (f ∘ φ) (volume.prod volume) := (hp.integrable_comp_emb
    φ.measurableEmbedding).mpr hf
  rw [← hp.integral_comp' f]
  change (∫ y, (f ∘ φ) y ∂volume.prod volume) = _
  fin_cases i
  · rw [integral_prod_symm _ hi]
    have he (w z : ℂ) : φ (z,w) = slice 0 w z := by
      ext k
      fin_cases k <;> norm_num [φ,MeasurableEquiv.finTwoArrow,slice,e]
    simp only [Function.comp_apply,he]
    rfl
  · rw [integral_prod _ hi]
    have he (w z : ℂ) : φ (w,z) = slice 1 w z := by
      ext k
      fin_cases k <;> norm_num [φ,MeasurableEquiv.finTwoArrow,slice,e]
    simp only [Function.comp_apply,he]
    rfl

theorem unit_area : volume.real unit.inner = π := by
  rw [measureReal_def,Disk.inner,Complex.volume_closedBall]
  simp [unit]

theorem integrate {S : Set CPhase} {f : Potential} {M : ℝ} (i : Digit)
    (hs : IsCompact S) (hb : S ⊆ bi 1) (hf : ContinuousOn f S) (hp : ∀ x ∈ S, 0 ≤ f x)
    (h : ∀ w ∈ unit.inner, ∫ z in (slice i w) ⁻¹' S, f (slice i w z) ≤ M) :
    ∫ x in S, f x ≤ π * M := by
  have hi : Integrable (S.indicator f) volume :=
    (integrable_indicator_iff hs.measurableSet).mpr (hf.integrableOn_compact hs)
  rw [← integral_indicator hs.measurableSet,fubini hi i]
  have hI : Integrable (unit.inner.indicator (fun _ => M)) volume :=
    (integrable_indicator_iff unit.compact.measurableSet).mpr
      (integrableOn_const unit.compact.measure_lt_top.ne)
  apply le_trans (b := ∫ w, unit.inner.indicator (fun _ => M) w)
  · apply integral_mono_of_nonneg (Eventually.of_forall fun w =>
      integral_nonneg fun _ => indicator_nonneg hp _) hI
    apply Eventually.of_forall
    intro w
    by_cases hw : w ∈ unit.inner
    · rw [indicator_of_mem hw]
      have hm := hs.measurableSet.preimage
        ((continuous_iff_continuousAt.mpr (fun z => (slice_hol i w z).continuousAt)).measurable)
      dsimp only
      rw [← show ((slice i w) ⁻¹' S).indicator (fun z => f (slice i w z)) =
          (fun z => S.indicator f (slice i w z)) from by
        ext z
        by_cases h' : slice i w z ∈ S <;> simp [Set.indicator,h'],integral_indicator hm]
      exact h w hw
    · have hz (z) : slice i w z ∉ S := fun hz => hw (by
        simpa [unit,Disk.inner] using ((slice_mem i zero_le_one).mp (hb hz)).1)
      simp [hz,indicator_of_notMem hw]
  · rw [integral_indicator unit.compact.measurableSet,setIntegral_const,unit_area,smul_eq_mul]

end K3HermanRings.Slicing
end
