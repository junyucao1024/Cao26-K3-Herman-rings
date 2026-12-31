module

public import K3HermanRings.Geometry.Connected
public import K3HermanRings.Residue.Volume
public import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic

/-! # Identity and maximum principles in the lifted atlas -/

@[expose] public noncomputable section

namespace K3HermanRings.Geometry

open Filter Projective Penteract Set Metric
open scoped Topology

variable {s t : Param} {V : Set (Surface s)} {p : Surface s}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def AnalyticOnCharts (V : Set (Surface s)) (f : Surface s → E) : Prop :=
  ∀ ⦃U j⦄, Chart U j → ∀ ⦃u⦄, u ∈ U → j u ∈ V → AnalyticAt ℂ (f ∘ j) u

def HolomorphicOn (V : Set (Surface s)) (f : Surface s → Surface t) : Prop :=
  ∀ ⦃U j⦄, Chart U j → ∀ ⦃u⦄, u ∈ U → j u ∈ V → HolAt (f ∘ j) u

theorem chart_cont {Y : Type} [TopologicalSpace Y] (h : Good s) {f : Surface s → Y}
    (hf : ∀ ⦃U j⦄, Chart U j → ∀ ⦃u⦄, u ∈ U → j u = p → ContinuousAt (f ∘ j) u) :
    ContinuousAt f p := by
  obtain ⟨U,j,u,hu,hj,rfl⟩ := atlas h p
  rw [ContinuousAt,← hj.map_nhds hu,tendsto_map'_iff]
  exact hf hj hu rfl

omit [CompleteSpace E] in
theorem AnalyticOnCharts.cont {f : Surface s → E}
    (hf : AnalyticOnCharts V f) (h : Good s) (hp : p ∈ V) : ContinuousAt f p :=
  chart_cont h fun _ _ hj _ hu he => (hf hj hu (he.symm ▸ hp)).continuousAt

theorem HolomorphicOn.cont {f : Surface s → Surface t}
    (hf : HolomorphicOn V f) (h : Good s) (hp : p ∈ V) : ContinuousAt f p :=
  chart_cont h fun _ _ hj _ hu he => (hf hj hu (he.symm ▸ hp)).cont

theorem propagate (h : Good s) (P : Surface s → Prop) (hc : IsPreconnected V)
    (hl : ∀ ⦃U j⦄, Chart U j → ∀ ⦃u⦄, u ∈ U → j u ∈ V →
      ∃ a : CPhase → E, AnalyticAt ℂ a u ∧ ∀ᶠ w in 𝓝 u, a w = 0 ↔ P (j w))
    (hp : p ∈ V) (he : ∀ᶠ q in 𝓝 p, P q) : ∀ q ∈ V, P q := by
  let W := {x | ∀ᶠ q in 𝓝 x, P q}
  have hw : closure W ∩ V ⊆ W := by
    rintro x ⟨hx,hv⟩
    obtain ⟨U,j,u,hu,hj,rfl⟩ := atlas h x
    obtain ⟨a,ha,he⟩ := hl hj hu hv
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
      ((hj.domain.eventually_mem hu).and (ha.eventually_analyticAt.and he))
    have hf := mem_closure_iff_frequently.mp hx
    rw [← hj.map_nhds hu,frequently_map] at hf
    obtain ⟨w,hw,hw'⟩ := (hf.and_eventually (ball_mem_nhds _ hr)).exists
    have he' : a =ᶠ[𝓝 w] (fun _ => 0) := by
      have hw'' : ∀ᶠ q in 𝓝 (j w), P q := hw
      filter_upwards [((hj.analytic _ (hb hw').1).cont.tendsto.eventually hw''),
        isOpen_ball.eventually_mem hw'] with y hy hy'
      exact (hb hy').2.2.mpr hy
    have ha' : AnalyticOnNhd ℂ a (ball u r) := fun _ hy => (hb hy).2.1
    have hz := ha'.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
      (convex_ball u r).isPreconnected hw' he'
    change ∀ᶠ q in 𝓝 (j u), P q
    rw [← hj.map_nhds hu,eventually_map]
    filter_upwards [ball_mem_nhds u hr] with y hy
    exact (hb hy).2.2.mp (hz hy)
  have hs : V ⊆ W :=
    hc.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ⟨p,hp,he⟩ hw
  exact fun q hq => (show ∀ᶠ x in 𝓝 q, P x from hs hq).self_of_nhds

theorem identity {f g : Surface s → E} (h : Good s) (hc : IsPreconnected V)
    (hf : AnalyticOnCharts V f) (hg : AnalyticOnCharts V g)
    (hp : p ∈ V) (he : f =ᶠ[𝓝 p] g) : EqOn f g V := by
  have ha := propagate (E := E) h (fun q => f q = g q) hc
    (fun _ j hj _ hu hv => ⟨_,(hf hj hu hv).sub (hg hj hu hv),
      Eventually.of_forall fun _ => sub_eq_zero⟩) hp he
  exact fun _ hq => ha _ hq

theorem map_identity {f g : Surface s → Surface t} (h : Good s) (ht : Good t)
    (hc : IsPreconnected V) (hf : HolomorphicOn V f) (hg : HolomorphicOn V g)
    (hp : p ∈ V) (he : f =ᶠ[𝓝 p] g) : EqOn f g V := by
  suffices ∀ q ∈ V, f q = g q from fun _ hq => this _ hq
  apply propagate (E := CPhase) h (fun q => f q = g q) hc _ hp he
  intro U j hj u hu hv
  have hf' := hf hj hu hv
  have hg' := hg hj hu hv
  by_cases hn : f (j u) = g (j u)
  · obtain ⟨D,k,v,hd,hk,hv'⟩ := atlas ht (f (j u))
    obtain ⟨Q,hQ,_,hr⟩ := hk.inverse v hd
    rw [hv'] at hQ hr
    have hQ' : Reads Q (g (j u)) := hn ▸ hQ
    have hr' : ∀ᶠ q in 𝓝 (g (j u)), k (Q q) = q := hn ▸ hr
    refine ⟨_,(hQ.hol hf').sub (hQ'.hol hg'),?_⟩
    filter_upwards [hf'.cont.tendsto.eventually hr,hg'.cont.tendsto.eventually hr'] with y hy hy'
    rw [Pi.sub_apply,sub_eq_zero]
    exact ⟨fun h' => hy.symm.trans ((congrArg k h').trans hy'),fun h' => congrArg Q h'⟩
  · refine ⟨fun _ => Model.basis 0,analyticAt_const,?_⟩
    filter_upwards [(hf'.cont.prodMk_nhds hg'.cont).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem hn)] with y hy
    exact iff_of_false (Cover.basis_ne 0) hy

theorem constant {f : Surface s → ℂ} (h : Good s) (hf : AnalyticOnCharts univ f) :
    ∃ c, ∀ p, f p = c := by
  have := connected h
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun _ => hf.cont h (mem_univ _)
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcont.norm.continuousOn
  obtain ⟨U,j,u,hu,hj,rfl⟩ := atlas h p
  have hm : IsLocalMax (norm ∘ (f ∘ j)) u := Eventually.of_forall fun w => hp (mem_univ (j w))
  have hd := (hf hj hu (mem_univ _)).eventually_analyticAt.mono fun _ h => h.differentiableAt
  have he : f =ᶠ[𝓝 (j u)] (fun _ => f (j u)) := by
    rw [← hj.map_nhds hu]
    exact eventually_map.mpr (Complex.eventually_eq_of_isLocalMax_norm hd hm)
  have ht := identity h isPreconnected_univ hf (fun _ _ _ _ _ _ => analyticAt_const)
    (mem_univ _) he
  exact ⟨_,fun q => ht (mem_univ q)⟩

end K3HermanRings.Geometry
end
