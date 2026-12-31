module

public import K3HermanRings.Volume.Change
import Mathlib.Tactic

/-!
# Construction of the volume measure by gluing
-/

@[expose] public noncomputable section

namespace K3HermanRings.Volume

open Filter Set MeasureTheory Projective Residue Penteract Geometry
open scoped Topology ENNReal

variable {s : Param} {U S : Set CPhase} {j : CPhase → Surface s}
  {E : Set (Surface s)} {μ ν : Measure (Surface s)}

def Compatible (μ : Measure (Surface s)) (O : Set (Surface s)) :=
  ∀ ⦃E⦄, MeasurableSet E → E ⊆ O → ∀ ⦃V k⦄, Chart V k → E ⊆ k '' V →
    μ E = localMeasure V k E

def HasVolume (μ : Measure (Surface s)) := Compatible μ univ

theorem chart_compatible (h : Good s) (hj : Chart U j) :
    Compatible (localMeasure U j) (j '' U) := by
  intro E hm hE V k hk hi
  have he : j '' (j ⁻¹' E ∩ U) = E := by rw [image_preimage_inter,inter_eq_self_of_subset_left hE]
  rw [← he]
  exact (change h hj hk (hj.meas_source hm) inter_subset_right (by rwa [he])).symm

theorem glue (h : Good s) : ∃ μ : Measure (Surface s), HasVolume μ := by
  let P (F : Set (Surface s)) := ∃ O : Set (Surface s), F ⊆ O ∧ IsOpen O ∧ ∃ μ, Compatible μ O
  have hc : P univ := by
    refine isCompact_univ.induction_on (p := P) ?_ ?_ ?_ ?_
    · refine ⟨∅,Subset.rfl,isOpen_empty,0,?_⟩
      intro E _ he V k _ _
      simp [subset_empty_iff.mp he]
    · rintro _ _ hF ⟨O,ho,hO,hμ⟩
      exact ⟨_,hF.trans ho,hO,hμ⟩
    · rintro F G ⟨O,ho,hO,μ,hμ⟩ ⟨Q,hq,hQ,ν,hν⟩
      refine ⟨_,union_subset_union ho hq,hO.union hQ,μ.restrict O + ν.restrict Oᶜ,?_⟩
      intro E hm hE V k hk hi
      have hd : E \ O ⊆ Q := fun _ hx => (hE hx.1).resolve_left hx.2
      rw [add_apply,Measure.restrict_apply hm,Measure.restrict_apply hm,
        hμ (hm.inter hO.measurableSet) inter_subset_right hk (inter_subset_left.trans hi)]
      change _ + ν (E \ O) = _
      rw [hν (hm.diff hO.measurableSet) hd hk (sdiff_subset.trans hi),
        measure_inter_add_sdiff _ hO.measurableSet]
    · intro p _
      obtain ⟨D,k,u,hu,hk,rfl⟩ := atlas h p
      exact ⟨_,mem_nhdsWithin_of_mem_nhds (hk.open_image.mem_nhds (mem_image_of_mem _ hu)),
        _,Subset.rfl,hk.open_image,_,chart_compatible h hk⟩
  obtain ⟨O,ho,_,μ,hμ⟩ := hc
  exact ⟨μ,fun _ hm he => hμ hm (he.trans ho)⟩

theorem eq_on_charts (h : Good s)
    (he : ∀ ⦃U j⦄, Chart U j → ∀ ⦃E⦄, MeasurableSet E → E ⊆ j '' U → μ E = ν E) :
    μ = ν := by
  let P (F : Set (Surface s)) := ∃ O : Set (Surface s), F ⊆ O ∧ IsOpen O ∧
    ∀ ⦃E⦄, MeasurableSet E → E ⊆ O → μ E = ν E
  have hc : P univ := by
    refine isCompact_univ.induction_on (p := P) ?_ ?_ ?_ ?_
    · exact ⟨∅,Subset.rfl,isOpen_empty,fun _ _ he => by simp [subset_empty_iff.mp he]⟩
    · rintro _ _ hF ⟨O,ho,hO,hμ⟩
      exact ⟨_,hF.trans ho,hO,hμ⟩
    · rintro F G ⟨O,ho,hO,hμ⟩ ⟨Q,hq,hQ,hν⟩
      refine ⟨_,union_subset_union ho hq,hO.union hQ,?_⟩
      intro E hm hE
      have hd : E \ O ⊆ Q := fun _ hx => (hE hx.1).resolve_left hx.2
      rw [← measure_inter_add_sdiff E hO.measurableSet,
        hμ (hm.inter hO.measurableSet) inter_subset_right,hν (hm.diff hO.measurableSet) hd,
        measure_inter_add_sdiff _ hO.measurableSet]
    · intro p _
      obtain ⟨D,k,u,hu,hk,rfl⟩ := atlas h p
      exact ⟨_,mem_nhdsWithin_of_mem_nhds (hk.open_image.mem_nhds (mem_image_of_mem _ hu)),
        _,Subset.rfl,hk.open_image,he hk⟩
  obtain ⟨O,ho,_,hμ⟩ := hc
  exact Measure.ext fun E hm => hμ hm ((subset_univ E).trans ho)

theorem HasVolume.unique (hμ : HasVolume μ) (hν : HasVolume ν) (h : Good s) : μ = ν :=
  eq_on_charts h fun _ _ hj _ hm hi =>
    (hμ hm (subset_univ _) hj hi).trans (hν hm (subset_univ _) hj hi).symm

theorem HasVolume.image (hμ : HasVolume μ) (hj : Chart U j)
    (hS : MeasurableSet S) (hs : S ⊆ U) :
    μ (j '' S) = ∫⁻ u in S, weight j u := by
  rw [hμ (hj.meas_image hS hs) (subset_univ _) hj (image_mono hs),local_image hj hS hs]

def area {s : Param} (h : Good s) : Measure (Surface s) := (glue h).choose

theorem area_spec (h : Good s) : HasVolume (area h) := (glue h).choose_spec

end K3HermanRings.Volume
end
