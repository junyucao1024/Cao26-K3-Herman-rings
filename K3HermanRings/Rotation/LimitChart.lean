module

public import K3HermanRings.Rotation.Preserves
public import K3HermanRings.Geometry.Inverse
import Mathlib.Tactic

/-!
# Holomorphic limits and their derivatives in local coordinates

The same target chart works throughout a fixed neighborhood for a
tail of the filter. This gives both holomorphicity and convergence of
the pulled back forms.
-/

public noncomputable section

namespace K3HermanRings.Rotation

open Set Filter Function Projective Geometry Residue Penteract
open scoped Topology

variable {s : Param} {T : Surface s ≃ₜ Surface s} {f : Surface s → Surface s}
  {j k : CPhase → Surface s} {U V : Set CPhase} {u : CPhase} {l : Filter ℤ}
  {a b : TwoTorus}

theorem along (ht : Tendsto (fun n : ℤ => ⇑(T^n)) l (𝓝 f)) (hj : Chart U j)
    (hu : u ∈ U) (hx : j u ∈ fatou T) :
    Tendsto (fun p : ℤ × CPhase => (T^p.1) (j p.2)) (l ×ˢ 𝓝 u) (𝓝 (f (j u))) :=
  (joint (interior_subset hx) (tendsto_pi_nhds.mp ht (j u))).comp
    (tendsto_id.prodMap (hj.analytic _ hu).cont.tendsto)

theorem target_near (ht : Tendsto (fun n : ℤ => ⇑(T^n)) l (𝓝 f))
    (hj : Chart U j) (hu : u ∈ U) (hx : j u ∈ fatou T) (hk : Chart V k)
    (hy : f (j u) ∈ k '' V) :
    ∃ W ∈ 𝓝 u, ∀ᶠ n : ℤ in l, MapsTo (⇑(T^n) ∘ j) W (k '' V) := by
  obtain ⟨P,hP,Q,hQ,h⟩ := eventually_prod_iff.mp
    ((along ht hj hu hx).eventually (hk.open_image.eventually_mem hy))
  exact ⟨{x | Q x},hQ,hP.mono fun _ hp _ hq => h hp hq⟩

theorem in_coordinates [l.NeBot] (h : Preserves T) (ht : Tendsto (fun n : ℤ => ⇑(T^n)) l (𝓝 f))
    (hj : Chart U j) (hu : u ∈ U) (hx : j u ∈ fatou T) (hk : Chart V k)
    (hy : f (j u) ∈ k '' V) :
    AnalyticAt ℂ (coord V k ∘ (f ∘ j)) u ∧
      Tendsto (fun n : ℤ => fderiv ℂ (coord V k ∘ (⇑(T^n) ∘ j)) u) l
        (𝓝 (fderiv ℂ (coord V k ∘ (f ∘ j)) u)) := by
  have hc (v) (hv : v ∈ U) (hv' : j v ∈ fatou T) : ContinuousAt (f ∘ j) v :=
    (ht.continuousAt_of_equicontinuousAt (interior_subset hv')).comp (hj.analytic _ hv).cont
  obtain ⟨W,hW,hw⟩ := target_near ht hj hu hx hk hy
  obtain ⟨D,hd,ho,hu'⟩ := mem_nhds_iff.mp (inter_mem hW (inter_mem (hj.domain.mem_nhds hu)
    (inter_mem ((hj.analytic _ hu).cont.preimage_mem_nhds ((fatou_open T).mem_nhds hx))
      ((hc u hu hx).preimage_mem_nhds (hk.open_image.mem_nhds hy)))))
  let G := fun n : ℤ => coord V k ∘ (⇑(T^n) ∘ j)
  have hG : ∀ᶠ n : ℤ in l, DifferentiableOn ℂ (G n) D := by
    filter_upwards [hw] with n hn
    intro v hv
    exact ((hk.coord_reads (hn (hd hv).1)).hol
      (((h.power n).push hj).analytic _ (hd hv).2.1)).differentiableAt.differentiableWithinAt
  have hg : TendstoLocallyUniformlyOn G (coord V k ∘ (f ∘ j)) l D := by
    apply jointly_uniform ho
    · intro v hv
      exact (hk.coord_cont (hd hv).2.2.2).comp (hc v (hd hv).2.1 (hd hv).2.2.1)
    · intro v hv
      exact (hk.coord_cont (hd hv).2.2.2).tendsto.comp
        (along ht hj (hd hv).2.1 (hd hv).2.2.1)
  exact ⟨limit_analytic ho hG hg hu',limit_derivative ho hG hg hu'⟩

theorem Limit.hol (hf : Limit T a b f) (hs : Good s) (h : Preserves T) :
    HolomorphicOn (fatou T) f := by
  intro U j hj u hu hx
  obtain ⟨V,k,v,hv,hk,he⟩ := atlas hs (f (j u))
  have hy : f (j u) ∈ k '' V := ⟨v,hv,he⟩
  obtain ⟨l,hl,_,ht⟩ := hf.filter
  exact hk.coord_hol ((hf.cont hx).comp (hj.analytic _ hu).cont) hy
    (in_coordinates h ht hj hu hx hk hy).1

theorem Limit.volume (hf : Limit T a b f) (hs : Good s) (h : Preserves T)
    (hj : Chart U j) (hu : u ∈ U) (hx : j u ∈ fatou T) (hk : Chart V k)
    (hy : f (j u) ∈ k '' V) :
    omega j u = omega k (coord V k (f (j u))) * (fderiv ℂ (coord V k ∘ (f ∘ j)) u).det := by
  obtain ⟨l,hl,_,ht⟩ := hf.filter
  have hd := (in_coordinates h ht hj hu hx hk hy).2
  have ht' := tendsto_pi_nhds.mp ht (j u)
  have hc := ((analytic hs hk (coord_mem hy)).continuousAt.tendsto.comp
    ((hk.coord_cont hy).tendsto.comp ht')).mul ((analytic_det _).continuousAt.tendsto.comp hd)
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds (x := omega j u) (f := l)) hc
  filter_upwards [ht'.eventually (hk.open_image.eventually_mem hy)] with n hn
  have ha := ((h.power n).push hj).analytic _ hu
  have he : ⇑(T^n) ∘ j =ᶠ[𝓝 u] k ∘ (coord V k ∘ (⇑(T^n) ∘ j)) :=
    (ha.cont.tendsto.eventually (hk.open_image.eventually_mem hn)).mono fun _ hy' =>
      (coord_spec hy').symm
  exact ((h.power n).volume hj hu).symm.trans
    (pullback hs (hk.analytic _ (coord_mem hn)) ha ((hk.coord_reads hn).hol ha) rfl he)

end K3HermanRings.Rotation
end
