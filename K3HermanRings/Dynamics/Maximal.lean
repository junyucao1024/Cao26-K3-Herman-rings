module

public import K3HermanRings.Dynamics.Volume
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Decomposition
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.PositiveSetCover
public import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Basic
import Mathlib.Tactic

/-!
# Exclusion of maximal-entropy measures from the Fatou set

An independent measure-theoretic proof. We do not assume that a
maximizing probability is ergodic or unique. Jacobs' formula forces
its ergodic components to maximize almost everywhere. Such a component
assigns zero mass to every compact subset of the two-sided Fatou set.
-/

public noncomputable section

namespace K3HermanRings

open Set Filter MeasureTheory MeasurableSpace Dynamics TauCeti
open scoped ENNReal Topology

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [StandardBorelSpace X] {T : X ≃ₜ X} {μ : Measure X} [IsProbabilityMeasure μ]

theorem maximizing_components (hp : MeasurePreserving T μ μ)
    (hmax : (measureEntropy μ T : EReal) = coverEntropy T univ)
    (hfin : coverEntropy T univ < ⊤) :
    ∀ᵐ x ∂μ, measureEntropy (ergodicComponentKernel μ T x) T = measureEntropy μ T := by
  have he : (fun x => measureEntropy (ergodicComponentKernel μ T x) T) ≤ᵐ[μ]
      fun _ => measureEntropy μ T := by
    filter_upwards [hp.ae_ergodic_ergodicComponentKernel] with x hx
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff,hmax]
    exact (measureEntropy_le_coverEntropyInf hx (by simp : ergodicComponentKernel μ T x univ ≠ 0)
      ).trans (coverEntropyInf_le_coverEntropy _ _)
  apply ae_eq_of_ae_le_of_lintegral_le he _ aemeasurable_const
  · rw [← hp.measureEntropy_eq_lintegral_ergodicComponentKernel,lintegral_const,
      measure_univ,mul_one]
  · rw [← hp.measureEntropy_eq_lintegral_ergodicComponentKernel]
    exact fun h => hfin.ne (by rw [← hmax,h,EReal.coe_ennreal_top])

theorem compact_null (hp : MeasurePreserving T μ μ)
    (hmax : (measureEntropy μ T : EReal) = coverEntropy T univ)
    (hpos : 0 < coverEntropy T univ) (hfin : coverEntropy T univ < ⊤)
    {K : Set X} (hk : IsCompact K) (hs : K ⊆ fatou T) : μ K = 0 := by
  rcases K.eq_empty_or_nonempty with rfl|hne
  · simp
  have hz := compact_entropy_zero hk hne hs
  have he : ∀ᵐ x ∂μ, ergodicComponentKernel μ T x K = 0 := by
    filter_upwards [hp.ae_ergodic_ergodicComponentKernel,maximizing_components hp hmax hfin]
      with x hx he
    by_contra hn
    have hlt := (measureEntropy_le_coverEntropyInf hx hn).trans (coverEntropyInf_le_coverEntropy _ _)
    rw [he,hmax,hz] at hlt
    exact hpos.not_ge hlt
  rw [measure_eq_lintegral_ergodicComponentKernel (T := T) hk.isClosed.measurableSet]
  exact (lintegral_congr_ae (show (fun x => ergodicComponentKernel μ T x K) =ᵐ[μ]
    (fun _ => 0) from he)).trans lintegral_zero

theorem maximal_support (hpos : 0 < coverEntropy T univ) (hfin : coverEntropy T univ < ⊤)
    {ν : ProbabilityMeasure X} (hν : IsMeasureOfMaximalEntropy T ν) :
    Disjoint (ν : Measure X).support (fatou T) := by
  rw [disjoint_left]
  intro x hx hp
  obtain ⟨K,hK,hx',hs⟩ := exists_compact_subset (fatou_open _) hp
  have hn := (Measure.mem_support_iff_forall _).mp hx K (mem_interior_iff_mem_nhds.mp hx')
  exact hn.ne' (compact_null (mem_invariantProbabilities.mp hν.mem_invariantProbabilities)
    hν.measureEntropy_eq hpos hfin hK hs)

theorem Realization.maximal_avoids_domains (R : Realization)
    (hpos : 0 < coverEntropy R.action univ) (hfin : coverEntropy R.action univ < ⊤)
    {ν : ProbabilityMeasure (Surface R.s)} (hν : IsMeasureOfMaximalEntropy R.action ν) :
    Disjoint (ν : Measure (Surface R.s)).support (R.W₀ ∪ R.W₁) :=
  (maximal_support hpos hfin hν).mono_right R.domains_fatou

end K3HermanRings
end
