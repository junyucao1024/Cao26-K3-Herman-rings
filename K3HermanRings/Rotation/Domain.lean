module

public import K3HermanRings.Rotation.LimitChart
import Mathlib.Tactic

/-! # Each limit preserves the entire rotation component -/

@[expose] public noncomputable section

namespace K3HermanRings.Rotation

open Set Projective Residue Geometry Penteract Filter
open scoped Topology

variable {s : Param} {T : Surface s ≃ₜ Surface s} {f g : Surface s → Surface s}
  {a b : TwoTorus} {p : Surface s}

theorem Limit.open_at (hf : Limit T a b f) (hs : Good s) (h : Preserves T)
    (hp : p ∈ fatou T) : map f (𝓝 p) = 𝓝 (f p) := by
  obtain ⟨U,j,u,hu,hj,rfl⟩ := atlas hs p
  obtain ⟨V,k,v,hv,hk,he⟩ := atlas hs (f (j u))
  have hy : f (j u) ∈ k '' V := ⟨v,hv,he⟩
  have ha := hf.hol hs h hj hu hp
  have hd := hf.volume hs h hj hu hp hk hy
  have hi := right_ne_zero_of_mul (hd ▸ nonvanishing hs hj hu :
    omega k (coord V k (f (j u))) * (fderiv ℂ (coord V k ∘ (f ∘ j)) u).det ≠ 0)
  rw [← hj.map_nhds hu,map_map]
  exact hk.open_of_regular ha.cont hy ((hk.coord_reads hy).hol ha) ((regular_iff _).mpr hi)

theorem Limit.fatou (hf : Limit T a b f) (hs : Good s) (h : Preserves T) :
    MapsTo f (fatou T) (fatou T) := by
  intro p hp
  rw [K3HermanRings.fatou,mem_interior_iff_mem_nhds,← hf.open_at hs h hp]
  change ∀ᶠ q in 𝓝 p, EquicontinuousAt (fun n : ℤ => ⇑(T^n)) (f q)
  filter_upwards [(fatou_open T).eventually_mem hp] with q hq
  have he : EquicontinuousAt (fun n : ℤ => ⇑(T^n) ∘ f) q :=
    family_equi (a := a) hq (fun n => ⟨_,hf.shift n⟩)
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  rw [← hf.open_at hs h hq,eventually_map]
  exact Metric.equicontinuousAt_iff_right.mp he ε hε

variable {r : ℝ} {j : CPhase → Surface s}

def domain (T : Surface s ≃ₜ Surface s) (j : CPhase → Surface s) :=
  connectedComponentIn (K3HermanRings.fatou T) (j 1)

theorem one_mem (hr : 0 < r) : (1 : CPhase) ∈ annuli r :=
  core_sub hr (by simpa using phaseExp_mem 0)

theorem annuli_sub (hj : Linearizes T r a j) : j '' annuli r ⊆ domain T j :=
  hj.connected.2.subset_connectedComponentIn (mem_image_of_mem _ (one_mem hj.pos)) hj.in_fatou

theorem domain_sub (T : Surface s ≃ₜ Surface s) (j : CPhase → Surface s) :
    domain T j ⊆ fatou T := connectedComponentIn_subset _ _

theorem domain_open (hs : Good s) (T : Surface s ≃ₜ Surface s) (j : CPhase → Surface s) :
    IsOpen (domain T j) := component_open hs (fatou_open _) _

theorem domain_connected (T : Surface s ≃ₜ Surface s) (j : CPhase → Surface s) :
    IsPreconnected (domain T j) := isPreconnected_connectedComponentIn

theorem base (hj : Linearizes T r a j) : j 1 ∈ domain T j :=
  annuli_sub hj (mem_image_of_mem _ (one_mem hj.pos))

theorem Limit.into (hf : Limit T a b f) (hs : Good s) (h : Preserves T)
    (hj : Linearizes T r a j) : MapsTo f (domain T j) (domain T j) := by
  have hs' : f (j 1) ∈ domain T j := by
    rw [hf.spins hj (one_mem hj.pos)]
    exact annuli_sub hj (mem_image_of_mem _ ((spin_mem b).mpr (one_mem hj.pos)))
  have hc : ContinuousOn f (domain T j) :=
    fun _ hp => (hf.cont (domain_sub _ _ hp)).continuousWithinAt
  have hh := ((domain_connected T j).image f hc).subset_connectedComponentIn
    (mem_image_of_mem f (base hj))
    (mapsTo_iff_image_subset.mp ((hf.fatou hs h).mono_left (domain_sub T j)))
  rw [← connectedComponentIn_eq hs'] at hh
  exact mapsTo_iff_image_subset.mpr hh

theorem Limit.unique (hf : Limit T a b f) (hg : Limit T a b g) (hs : Good s)
    (h : Preserves T) (hj : Linearizes T r a j) : EqOn f g (domain T j) := by
  apply map_identity hs hs (domain_connected T j)
    (fun _ _ hk _ hu hp => hf.hol hs h hk hu (domain_sub _ _ hp))
    (fun _ _ hk _ hu hp => hg.hol hs h hk hu (domain_sub _ _ hp)) (base hj)
  rw [← hj.chart.map_nhds (one_mem hj.pos)]
  apply eventually_map.mpr
  filter_upwards [(annuli_open _).eventually_mem (one_mem hj.pos)] with v hv
  exact (hf.spins hj hv).trans (hg.spins hj hv).symm

end K3HermanRings.Rotation
end
