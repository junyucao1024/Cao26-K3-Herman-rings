module

public import K3HermanRings.Rotation.Separation
public import K3HermanRings.Dynamics.Tori
import Mathlib.Tactic

/-!
# Reversibility on Fatou components and on the real tori
-/

@[expose] public noncomputable section

namespace K3HermanRings

open Projective Rotation Penteract Filter Set
open scoped Topology

namespace Deck

variable {s : Param} (h : Good s)

theorem power_reverse (n : ℤ) (p : Surface s) :
    (T h ^ n) (A h p) = A h ((T h ^ (-n)) p) := by
  have hh : SemiconjBy (A h) (T h)⁻¹ (T h) :=
    Homeomorph.ext fun q => (reverses h q).symm
  have he := (hh.zpow_right n).eq
  rw [inv_zpow,← zpow_neg] at he
  exact (congrArg (fun f : Surface s ≃ₜ Surface s => f p) he).symm

theorem A_maps_fatou : MapsTo (A h) (fatou (T h)) (fatou (T h)) := by
  intro p hp
  rw [fatou,mem_interior_iff_mem_nhds,← (A h).map_nhds_eq p]
  change ∀ᶠ q in 𝓝 p, EquicontinuousAt (fun n : ℤ => ⇑(T h ^ n)) (A h q)
  filter_upwards [(fatou_open _).eventually_mem hp] with q hq
  have he : EquicontinuousAt (fun n : ℤ => ⇑(T h ^ n)) q := interior_subset hq
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous (A h).continuous) ε hε
  rw [← (A h).map_nhds_eq q,eventually_map]
  filter_upwards [Metric.equicontinuousAt_iff_right.mp he δ hδ] with v hv n
  rw [power_reverse,power_reverse]
  exact hd (hv (-n))

theorem A_component (p : Surface s) (hp : p ∈ fatou (T h)) :
    A h '' connectedComponentIn (fatou (T h)) p =
      connectedComponentIn (fatou (T h)) (A h p) := by
  have hh (x) (hx : x ∈ fatou (T h)) : A h '' connectedComponentIn (fatou (T h)) x ⊆
      connectedComponentIn (fatou (T h)) (A h x) :=
    (isPreconnected_connectedComponentIn.image _ (A h).continuous.continuousOn)
      |>.subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hx))
        ((A_maps_fatou h).mono_left (connectedComponentIn_subset _ _)).image_subset
  refine Subset.antisymm (hh p hp) ?_
  have he := hh _ (A_maps_fatou h hp)
  rw [A_A] at he
  exact fun q hq => ⟨_,he (mem_image_of_mem _ hq),A_A h q⟩

end Deck

namespace Rotation

theorem component_invariant {s : Param} (hs : Good s)
    {T : Surface s ≃ₜ Surface s} {r : ℝ} {a : TwoTorus} {j : CPhase → Surface s}
    (h : Preserves T) (hj : Linearizes T r a j) (n : ℤ) :
    (T ^ n) '' domain T j = domain T j := by
  refine Subset.antisymm ((member T a n).into hs h hj).image_subset ?_
  intro x hx
  refine ⟨_,(member T a (-n)).into hs h hj hx,?_⟩
  rw [zpow_neg,Homeomorph.inv_apply,Homeomorph.apply_symm_apply]

end Rotation

namespace Realization

open Deck

variable (R : Realization)

theorem swap_components : A R.good '' R.U₀ = R.U₁ :=
  A_component R.good _ (domain_sub _ _ (base R.first))

theorem fatou_disconnected : ¬ IsPreconnected (fatou R.action) := by
  intro hc
  have h₀ : R.U₀ = fatou R.action := hc.connectedComponentIn (domain_sub _ _ (base R.first))
  have h₁ : R.U₁ = fatou R.action := hc.connectedComponentIn (domain_sub _ _ (base R.second))
  exact R.distinct_components (h₀.trans h₁.symm)

theorem fatou_component₀ {p : Surface R.s} (hp : p ∈ R.W₀) :
    connectedComponentIn (fatou R.action) p = R.U₀ :=
  (connectedComponentIn_eq (annuli_sub R.first hp)).symm

theorem fatou_component₁ {p : Surface R.s} (hp : p ∈ R.W₁) :
    connectedComponentIn (fatou R.action) p = R.U₁ :=
  (connectedComponentIn_eq (annuli_sub R.second hp)).symm

theorem stable₀ (n : ℤ) : (R.action ^ n) '' R.U₀ = R.U₀ :=
  component_invariant R.good (deck R.good) R.first n

theorem stable₁ (n : ℤ) : (R.action ^ n) '' R.U₁ = R.U₁ :=
  component_invariant R.good (deck R.good) R.second n

def coupled : R.M₀ ≃ₜ R.M₁ := R.first.torus.symm.trans R.second.torus

theorem coupled_apply (p : R.M₀) : (R.coupled p).val = A R.good p.val := by
  obtain ⟨x,rfl⟩ := R.first.torus.surjective p
  change (R.second.torus (R.first.torus.symm (R.first.torus x))).val = _
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem coupled_reverse (p : R.M₀) (n : ℤ) :
    (R.action ^ n) (R.coupled p).val = A R.good ((R.action ^ (-n)) p.val) := by
  rw [coupled_apply]
  exact power_reverse _ _ _

end Realization
end K3HermanRings
end
