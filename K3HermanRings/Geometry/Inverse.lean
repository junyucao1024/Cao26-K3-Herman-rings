module

public import K3HermanRings.Residue.Volume
import Mathlib.Tactic

/-! # A single holomorphic inverse on the entire chart image -/

@[expose] public noncomputable section

namespace K3HermanRings.Projective

open Filter Function Set
open scoped Topology

variable {s : Param} {U : Set CPhase} {j : CPhase → Surface s}
  {p : Surface s} {u : CPhase}

def coord (U : Set CPhase) (j : CPhase → Surface s) := invFunOn j U

theorem Chart.coord_apply (h : Chart U j) (hu : u ∈ U) : coord U j (j u) = u :=
  h.inj.leftInvOn_invFunOn hu

theorem coord_mem (hp : p ∈ j '' U) : coord U j p ∈ U := (invFunOn_pos hp).1

theorem coord_spec (hp : p ∈ j '' U) : j (coord U j p) = p := (invFunOn_pos hp).2

theorem Reads.congr {Q R : Surface s → CPhase} (h : Reads Q p) (he : Q =ᶠ[𝓝 p] R) :
    Reads R p := by
  intro x hx
  obtain ⟨G,hG,hg⟩ := h hx
  have hh : {q | Q q = R q} ∈ 𝓝 p := he
  rw [nhds_subtype_eq_comap] at hh
  obtain ⟨V,hV,hv⟩ := mem_comap.mp hh
  rw [← hx.eq] at hV
  refine ⟨G,hG,?_⟩
  filter_upwards [hg,hx.cont.preimage_mem_nhds hV] with y hy hh'
  intro q hq
  exact (hy q hq).trans (hv (show q.val ∈ V from hq.eq ▸ hh'))

theorem Chart.coord_reads (h : Chart U j) (hp : p ∈ j '' U) : Reads (coord U j) p := by
  obtain ⟨u,hu,rfl⟩ := hp
  obtain ⟨Q,hQ,_,_,hq⟩ := h.inverse_germ hu
  apply hQ.congr
  rw [← h.map_nhds hu]
  apply eventually_map.mpr
  filter_upwards [hq,h.domain.eventually_mem hu] with w hw hw'
  exact hw.trans (h.coord_apply hw').symm

theorem Chart.coord_cont (h : Chart U j) (hp : p ∈ j '' U) : ContinuousAt (coord U j) p :=
  (h.coord_reads hp).cont

theorem HolAt.pre {g : CPhase → CPhase} (ha : AnalyticAt ℂ g u) (h : HolAt j (g u)) :
    HolAt (j ∘ g) u := by
  obtain ⟨G,hG,hg⟩ := h
  exact ⟨G ∘ g,hG.comp ha,ha.continuousAt.tendsto.eventually hg⟩

theorem HolAt.congr {k : CPhase → Surface s} (h : HolAt j u) (he : j =ᶠ[𝓝 u] k) :
    HolAt k u := by
  obtain ⟨G,hG,hg⟩ := h
  refine ⟨G,hG,?_⟩
  filter_upwards [hg,he] with w hw he'
  exact he' ▸ hw

theorem Chart.coord_hol {k : CPhase → Surface s} (hj : Chart U j)
    (hc : ContinuousAt k u) (hp : k u ∈ j '' U) (ha : AnalyticAt ℂ (coord U j ∘ k) u) :
    HolAt k u := by
  apply (HolAt.pre ha (hj.analytic _ (coord_mem hp))).congr
  exact (hc.tendsto.eventually (hj.open_image.eventually_mem hp)).mono fun _ hw => coord_spec hw

theorem Chart.open_of_regular {k : CPhase → Surface s} (hj : Chart U j)
    (hc : ContinuousAt k u) (hp : k u ∈ j '' U) (ha : AnalyticAt ℂ (coord U j ∘ k) u)
    (hi : (fderiv ℂ (coord U j ∘ k) u).IsInvertible) :
    map k (𝓝 u) = 𝓝 (k u) := by
  obtain ⟨g,hg,he,_,hr⟩ := Geometry.analytic_inverse ha hi
  refine le_antisymm hc ?_
  have ht := hj.map_nhds (coord_mem hp)
  rw [coord_spec hp] at ht
  rw [← ht]
  have hn : Tendsto g (𝓝 (coord U j (k u))) (𝓝 u) := by
    simpa only [he] using! hg.continuousAt.tendsto
  have hh : k ∘ g =ᶠ[𝓝 (coord U j (k u))] j := by
    filter_upwards [hr,(hc.tendsto.comp hn).eventually (hj.open_image.eventually_mem hp)]
      with w hw hw'
    exact (coord_spec hw').symm.trans (congrArg j hw)
  rw [← map_congr hh,← map_map]
  exact map_mono hn

end K3HermanRings.Projective
end
