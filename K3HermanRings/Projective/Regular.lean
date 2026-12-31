module

public import K3HermanRings.Projective.Polynomial
import Mathlib.Tactic

/-!
# Regular maps defined over ℝ in product projective coordinates

One polynomial denominator cuts out a principal open at a given lift.
The output is a nonzero lift in every factor throughout this open
on the affine cone of the surface.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Projective

open Filter Set
open scoped Topology

def project (x : Lift) : Ambient := (proj x.1,proj x.2)
def liftRep (p : Ambient) : Lift := (rep p.1,rep p.2)

variable {s t r : Param} {p : Surface s} {x : Lift}

structure Represents (x : Lift) (p : Surface s) : Prop where
  first : Valid x.1
  second : Valid x.2
  eq : project x = p.val

theorem represents_rep (p : Surface s) : Represents (liftRep p.val) p :=
  ⟨valid_rep _,valid_rep _,Prod.ext (proj_rep _) (proj_rep _)⟩

theorem Represents.equations (h : Represents x p) : eqns s x.1 x.2 = 0 :=
  (locus_iff s h.first h.second).mp (h.eq.symm ▸ p.property : project x ∈ locus s)

theorem Represents.unique {q : Surface s} (hp : Represents x p) (hq : Represents x q) : p = q :=
  Subtype.ext (hp.eq.symm.trans hq.eq)

theorem Represents.cont (h : Represents x p) : ContinuousAt project x :=
  ((proj_cont h.first).comp continuousAt_fst).prodMk_nhds
    ((proj_cont h.second).comp continuousAt_snd)

theorem Represents.real (h : Represents x p) : Represents (star x) (realStructure s p) := by
  refine ⟨h.first.star,h.second.star,?_⟩
  change (proj (star x.1),proj (star x.2)) = (conjPair p.val.1,conjPair p.val.2)
  rw [← conjPair_proj h.first,← conjPair_proj h.second,← h.eq]
  rfl

theorem local_rep (p : Surface s) :
    ∃ g : Surface s → Lift, ContinuousAt g p ∧ ∀ᶠ q in 𝓝 p, Represents (g q) q := by
  obtain ⟨f,g,hf,hg,h⟩ := local_reps p.val
  refine ⟨fun q => (f q.val,g q.val),(hf.prodMk_nhds hg).comp continuous_subtypeVal.continuousAt,?_⟩
  filter_upwards [continuous_subtypeVal.continuousAt.tendsto.eventually h] with q hq
  exact ⟨hq.1,hq.2.1,hq.2.2⟩

def RegularMap (f : Surface s → Surface t) :=
  ∀ ⦃x : Lift⦄ ⦃p : Surface s⦄, Represents x p →
    ∃ (D : Lift → ℂ) (H : Lift → Lift), Poly D ∧ PolyMap H ∧ D x ≠ 0 ∧
      ∀ ⦃y : Lift⦄ ⦃q : Surface s⦄, Represents y q → D y ≠ 0 → Represents (H y) (f q)

variable {f : Surface s → Surface t} {g : Surface t → Surface r}

theorem RegularMap.comp (hg : RegularMap g) (hf : RegularMap f) : RegularMap (g ∘ f) := by
  intro x p hp
  obtain ⟨a,F,ha,hF,h₀,h⟩ := hf hp
  obtain ⟨b,G,hb,hG,h₁,k⟩ := hg (h hp h₀)
  refine ⟨fun x => a x * b (F x),G ∘ F,ha.mul (hb.comp hF),hG.comp hF,mul_ne_zero h₀ h₁,?_⟩
  intro y q hq hn
  exact k (h hq (left_ne_zero_of_mul hn)) (right_ne_zero_of_mul hn)

theorem regular_id (s : Param) : RegularMap (id : Surface s → Surface s) := by
  intro _ _ _
  exact ⟨_,id,Poly.const 1,id_poly,by norm_num,fun _ _ h _ => h⟩

theorem RegularMap.continuous (hf : RegularMap f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨u,hu,h⟩ := local_rep p
  obtain ⟨D,H,hD,hH,hn,k⟩ := hf h.self_of_nhds
  have hc := (k h.self_of_nhds hn).cont.comp (f := H ∘ u)
    (hH.diff.continuous.continuousAt.comp hu)
  have he : (fun q => (f q).val) =ᶠ[𝓝 p] project ∘ H ∘ u := by
    filter_upwards [h,(hD.diff.continuous.continuousAt.comp hu).eventually_ne hn] with q hq hn'
    exact (k hq hn').eq.symm
  exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hc.congr_of_eventuallyEq he)

theorem RegularMap.commutes (hf : RegularMap f) (p : Surface s) :
    f (realStructure s p) = realStructure t (f p) := by
  have hp := represents_rep p
  obtain ⟨D,H,hD,hH,h₀,h⟩ := hf hp
  have hs := h hp.real (by rw [hD.real]; exact star_ne_zero.mpr h₀)
  rw [hH.real] at hs
  exact hs.unique (h hp h₀).real

theorem RegularMap.maps_real (hf : RegularMap f) : MapsTo f (realLocus s) (realLocus t) := by
  intro p hp
  rw [real_iff_fixed,← hf.commutes,(real_iff_fixed _).mp hp]

end K3HermanRings.Projective
end
