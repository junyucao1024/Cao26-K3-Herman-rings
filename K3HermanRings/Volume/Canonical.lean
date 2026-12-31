module

public import K3HermanRings.Volume.Probability
import Mathlib.Tactic

/-!
# The canonical probability and its invariance

Pulling a volume form through an arbitrary biholomorphism produces a
constant multiple. Integrating over the whole surface fixes the norm.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Volume

open Set Filter Projective Residue Penteract MeasureTheory Deck
open scoped Topology ENNReal

variable {s : Param} (h : Good s) {μ : Measure (Surface s)} {η : TwoForm s}

def Induced (η : TwoForm s) (μ : Measure (Surface s)) :=
  ∀ ⦃U j⦄, Chart U j → ∀ ⦃S⦄, MeasurableSet S → S ⊆ U →
    μ (j '' S) = ∫⁻ u in S, ENNReal.ofReal (‖η.val j u‖ ^ 2)

def Nonzero (η : TwoForm s) :=
  ∃ U j u, Chart U j ∧ u ∈ U ∧ η.val j u ≠ 0

theorem induced_canonical : Induced (canonical h) (area h) :=
  fun _ _ hj _ hS hs => mass_image h hj hS hs

theorem induced_iff : Induced η μ ↔ ∃ c : ℂ, μ = ENNReal.ofReal (‖c‖^2) • area h ∧
    ∀ ⦃U j⦄, Chart U j → ∀ ⦃u⦄, u ∈ U → η.val j u = c * omega j u := by
  have hf (c : ℂ) (hc : ∀ ⦃U j⦄, Chart U j → ∀ ⦃u⦄, u ∈ U → η.val j u = c * omega j u) :
      Induced η (ENNReal.ofReal (‖c‖^2) • area h) := by
    intro U j hj S hS hs
    change ENNReal.ofReal _ * area h (j '' S) = _
    rw [mass_image h hj hS hs,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_congr_fun hS
    intro u hu
    dsimp only
    rw [hc hj (hs hu),norm_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
    rfl
  constructor
  · intro hμ
    obtain ⟨c,hc,_⟩ := η.scalar h
    refine ⟨c,eq_on_charts h ?_,hc⟩
    intro U j hj E hE he
    have he' : j '' (j ⁻¹' E ∩ U) = E := by
      rw [image_preimage_inter,inter_eq_self_of_subset_left he]
    rw [← he',hμ hj (hj.meas_source hE) inter_subset_right,
      hf c hc hj (hj.meas_source hE) inter_subset_right]
  · rintro ⟨c,rfl,hc⟩
    exact hf c hc

include h in
theorem induced_exists (η : TwoForm s) : ∃ μ, Induced η μ := by
  obtain ⟨c,hc,_⟩ := η.scalar h
  exact ⟨_,(induced_iff h).mpr ⟨c,rfl,hc⟩⟩

theorem independent (hη : Nonzero η) (hμ : Induced η μ) :
    (μ univ)⁻¹ • μ = probability h := by
  obtain ⟨U,j,u,hj,hu,hn⟩ := hη
  obtain ⟨c,rfl,hc⟩ := (induced_iff h).mp hμ
  rw [hc hj hu] at hn
  have hp := (ENNReal.ofReal_pos.mpr (pow_pos
    (norm_pos_iff.mpr (left_ne_zero_of_mul hn)) 2)).ne'
  rw [smul_smul]
  change ((ENNReal.ofReal _ * area h univ)⁻¹ * _) • _ = _
  rw [ENNReal.mul_inv (Or.inl hp) (Or.inl ENNReal.ofReal_ne_top),mul_right_comm,
    ENNReal.inv_mul_cancel hp ENNReal.ofReal_ne_top,one_mul]
  rfl

def Charts (f : Surface s ≃ₜ Surface s) :=
  ∀ ⦃U j⦄, Chart U j → Chart U (f ∘ j)

variable {f : Surface s ≃ₜ Surface s}

def pullForm (hf : Charts f) : TwoForm s where
  val := fun j => omega (f ∘ j)
  hol := fun _ _ hj _ hu => analytic h (hf hj) hu
  pull := by
    intro U V j k u v hj hk hu hv g hg he hr
    exact pullback h ((hf hj).analytic u hu) ((hf hk).analytic v hv) hg he
      (hr.mono fun _ hw => congrArg f hw)

theorem invariant (hf : Charts f.symm) : MeasurePreserving f (area h) (area h) := by
  have hh : Induced (pullForm h hf) ((area h).map f) := by
    intro U j hj S hS hs
    rw [Measure.map_apply f.continuous.measurable (hj.meas_image hS hs),
      ← image_eq_preimage_of_inverse f.apply_symm_apply f.symm_apply_apply,image_image]
    exact mass_image h (hf hj) hS hs
  obtain ⟨c,hc,_⟩ := (induced_iff h).mp hh
  have he := congrArg (fun μ : Measure (Surface s) => μ univ) hc
  change (area h).map f univ = ENNReal.ofReal _ * _ at he
  rw [Measure.map_apply f.continuous.measurable MeasurableSet.univ,preimage_univ] at he
  have hn := (ENNReal.mul_left_inj (total_pos h).ne' (measure_ne_top _ _)).mp
    (he.symm.trans (one_mul _).symm)
  rw [hn,one_smul] at hc
  exact ⟨f.continuous.measurable,hc⟩

theorem prob_invariant (hf : Charts f.symm) :
    MeasurePreserving f (probability h) (probability h) := by
  refine ⟨f.continuous.measurable,?_⟩
  rw [probability,Measure.map_smul _ f.continuous.measurable.aemeasurable,(invariant h hf).map_eq]

theorem deck_invariant : MeasurePreserving (T h) (probability h) (probability h) :=
  prob_invariant h fun _ _ hj => hj.post _ (T_inv_regular h) (T_regular h)

end K3HermanRings.Volume

namespace K3HermanRings.Realization

open Volume MeasureTheory

variable (R : Realization)

theorem canonical_volume :
    MeasurePreserving R.action (probability R.good) (probability R.good) ∧
    (0 < probability R.good R.W₀ ∧ probability R.good R.W₀ < 1) ∧
    (0 < probability R.good R.W₁ ∧ probability R.good R.W₁ < 1) ∧
    ¬ Ergodic R.action (probability R.good) :=
  ⟨deck_invariant R.good,(R.positive_volumes _).1,(R.positive_volumes _).2,R.not_ergodic _⟩

end K3HermanRings.Realization
end
