module

public import K3HermanRings.Projective.Regular
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.Tactic

/-!
# Holomorphicity in homogeneous coordinates

An incoming map locally admits holomorphic lifts to all four punctured
planes. For an outgoing map we require a local extension in the eight
complex variables at every lift. The chart condition includes a
holomorphic inverse germ at every point of its image.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Projective

open Set Filter
open scoped Topology

variable {s t : Param} {p : Surface s} {U : Set CPhase} {u : CPhase}
  {j : CPhase → Surface s} {F : Surface s → CPhase}

def HolAt (j : CPhase → Surface s) (u : CPhase) :=
  ∃ g : CPhase → Lift, AnalyticAt ℂ g u ∧ ∀ᶠ z in 𝓝 u, Represents (g z) (j z)

def Reads (F : Surface s → CPhase) (p : Surface s) :=
  ∀ ⦃x : Lift⦄, Represents x p → ∃ g : Lift → CPhase, AnalyticAt ℂ g x ∧
    ∀ᶠ y in 𝓝 x, ∀ q, Represents y q → g y = F q

structure Chart (U : Set CPhase) (j : CPhase → Surface s) : Prop where
  domain : IsOpen U
  inj : InjOn j U
  analytic : ∀ u ∈ U, HolAt j u
  inverse : ∀ u ∈ U, ∃ F, Reads F (j u) ∧ F (j u) = u ∧ ∀ᶠ q in 𝓝 (j u), j (F q) = q

theorem PolyMap.analytic {H : Lift → Lift} (h : PolyMap H) (x : Lift) : AnalyticAt ℂ H x :=
  h.diff.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ _ (mem_univ _)

theorem HolAt.cont (h : HolAt j u) : ContinuousAt j u := by
  obtain ⟨g,hg,he⟩ := h
  have hc := he.self_of_nhds.cont.comp (f := g) hg.continuousAt
  exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    (hc.congr_of_eventuallyEq (he.mono fun _ e => e.eq.symm))

theorem Reads.cont (h : Reads F p) : ContinuousAt F p := by
  obtain ⟨v,hv,hv'⟩ := local_rep p
  obtain ⟨g,hg,he⟩ := h hv'.self_of_nhds
  have hh : F =ᶠ[𝓝 p] g ∘ v := by
    filter_upwards [hv',hv.tendsto.eventually he] with q hq h'
    exact (h' _ hq).symm
  exact (hg.continuousAt.comp hv).congr_of_eventuallyEq hh

theorem Reads.hol (h : Reads F (j u)) (hj : HolAt j u) : AnalyticAt ℂ (F ∘ j) u := by
  obtain ⟨v,hv,hv'⟩ := hj
  obtain ⟨g,hg,he⟩ := h hv'.self_of_nhds
  apply (hg.comp hv).congr
  filter_upwards [hv',hv.continuousAt.tendsto.eventually he] with q hq h'
  exact h' _ hq

theorem HolAt.post {f : Surface s → Surface t} (h : HolAt j u) (hf : RegularMap f) :
    HolAt (f ∘ j) u := by
  obtain ⟨v,hv,hv'⟩ := h
  obtain ⟨D,H,hD,hH,hn,he⟩ := hf hv'.self_of_nhds
  refine ⟨H ∘ v,(hH.analytic _).comp hv,?_⟩
  filter_upwards [hv',(hD.diff.continuous.continuousAt.comp hv.continuousAt).eventually_ne hn]
    with z hz hne
  exact he hz hne

theorem Reads.pre {f : Surface t → Surface s} {q : Surface t}
    (h : Reads F (f q)) (hf : RegularMap f) : Reads (F ∘ f) q := by
  intro x hx
  obtain ⟨D,H,hD,hH,hn,he⟩ := hf hx
  obtain ⟨v,hv,hv'⟩ := h (he hx hn)
  refine ⟨v ∘ H,hv.comp (hH.analytic _),?_⟩
  filter_upwards [hD.diff.continuous.continuousAt.eventually_ne hn,
    (hH.diff.continuous.tendsto x).eventually hv'] with y hy hy'
  exact fun q hq => hy' _ (he hq hy)

theorem Chart.post (h : Chart U j) (f : Surface s ≃ₜ Surface t)
    (hf : RegularMap f) (hg : RegularMap f.symm) : Chart U (f ∘ j) := by
  refine ⟨h.domain,f.injective.comp_injOn h.inj,fun u hu => (h.analytic u hu).post hf,?_⟩
  intro z hz
  obtain ⟨G,hG,he,hj⟩ := h.inverse z hz
  have hn : Reads G (f.symm (f (j z))) := by rwa [f.symm_apply_apply]
  refine ⟨G ∘ f.symm,hn.pre hg,by simp [he],?_⟩
  have ht : Tendsto f.symm (𝓝 (f (j z))) (𝓝 (j z)) := by
    simpa using f.symm.continuous.tendsto (f (j z))
  filter_upwards [ht.eventually hj] with p hp
  exact (congrArg f hp).trans (f.apply_symm_apply p)

theorem Chart.map_nhds (h : Chart U j) (hu : u ∈ U) : map j (𝓝 u) = 𝓝 (j u) := by
  obtain ⟨F,hF,he,hj⟩ := h.inverse u hu
  exact le_antisymm (h.analytic u hu).cont
    (le_map_of_right_inverse (mba := F) hj (by simpa only [he] using hF.cont.tendsto))

theorem Chart.open_image (h : Chart U j) : IsOpen (j '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  rw [← h.map_nhds hz]
  exact image_mem_map (h.domain.mem_nhds hz)

theorem Chart.transition {k : CPhase → Surface s} {v : CPhase} (h : Chart U j)
    (hu : u ∈ U) (hk : HolAt k v) (he : k v = j u) :
    ∃ g, AnalyticAt ℂ g v ∧ g v = u ∧ ∀ᶠ w in 𝓝 v, g w ∈ U ∧ j (g w) = k w := by
  obtain ⟨F,hF,h₁,h₂⟩ := h.inverse u hu
  rw [← he] at hF h₁ h₂
  have hg := hF.hol hk
  refine ⟨F ∘ k,hg,h₁,?_⟩
  exact (hg.continuousAt.tendsto.eventually
    (show ∀ᶠ w in 𝓝 ((F ∘ k) v), w ∈ U from h.domain.mem_nhds (by rw [Function.comp_apply,h₁]; exact hu))).and
      (hk.cont.tendsto.eventually h₂)

end K3HermanRings.Projective
end
