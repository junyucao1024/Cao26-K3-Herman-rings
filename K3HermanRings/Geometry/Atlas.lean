module

public import K3HermanRings.Geometry.Submersion
import Mathlib.Tactic

/-! # A holomorphic atlas on the complete intersection -/

public noncomputable section

namespace K3HermanRings.Geometry

open Filter Set Projective Penteract
open scoped Topology

variable {s : Param} {j : CPhase → Surface s} {u : CPhase}

theorem chart_of_germ (g : Surface s → CPhase)
    (hj : ∀ᶠ w in 𝓝 u, HolAt j w ∧ Reads g (j w) ∧ g (j w) = w)
    (hg : ∀ᶠ q in 𝓝 (j u), j (g q) = q) :
    ∃ U, u ∈ U ∧ Chart U j := by
  have hh := hj.self_of_nhds.1.cont.tendsto.eventually (eventually_eventually_nhds.mpr hg)
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp (hj.and hh)
  refine ⟨U,hu,ho,?_,fun _ hw => (hU hw).1.1,fun _ hw =>
    ⟨g,(hU hw).1.2.1,(hU hw).1.2.2,(hU hw).2⟩⟩
  intro v hv w hw he
  exact (hU hv).1.2.2.symm.trans ((congrArg g he).trans (hU hw).1.2.2)

namespace Frame

variable (F : Frame) {p : Surface s} {L : Row}

theorem chart (hp : F.sees p.val) (hi : (L.prod (F.J s (F.readOn p))).IsInvertible) :
    ∃ j : CPhase → Surface s, ∃ U, L (F.readOn p) ∈ U ∧ Chart U j ∧
      j (L (F.readOn p)) = p ∧ ∀ᶠ w in 𝓝 (L (F.readOn p)), L (F.readOn (j w)) = w := by
  classical
  obtain ⟨f,hf,hf',hr,hl⟩ := F.parameters (F.zero hp) hi
  let j : CPhase → Surface s := fun u =>
    if he : F.sectionAt s (f u) = 0 then ⟨F.param (f u),(F.locus_param s _).mpr he⟩ else p
  have hj : ∀ᶠ w in 𝓝 (L (F.readOn p)), (j w).val = F.param (f w) ∧ L (f w) = w := by
    filter_upwards [hr] with w hw
    exact ⟨by simp only [j,dite_eq_left hw.2],hw.1⟩
  have hp' : j (L (F.readOn p)) = p := by
    apply Subtype.ext
    rw [hj.self_of_nhds.1,hf',readOn,F.param_read hp]
  have he : ∀ᶠ w in 𝓝 (L (F.readOn p)), HolAt j w ∧ Reads (L ∘ F.readOn) (j w) ∧
      L (F.readOn (j w)) = w := by
    filter_upwards [hj,hf.eventually_analyticAt,eventually_eventually_nhds.mpr hj] with w hw ha h
    refine ⟨⟨F.lift ∘ f,(F.lift_analytic _).comp ha,?_⟩,F.reads ?_ L,?_⟩
    · filter_upwards [h] with v hv
      exact ⟨F.one.valid _,F.two.valid _,hv.1.symm⟩
    · rw [hw.1]; exact F.sees_param _
    · rw [readOn,hw.1,F.read_param,hw.2]
  have hk : ∀ᶠ q in 𝓝 (j (L (F.readOn p))), j (L (F.readOn q)) = q := by
    rw [hp']
    have hc := F.read_cont hp
    filter_upwards [F.neighborhood hp,hc.tendsto.eventually hl,
      (L.continuous.continuousAt.comp hc).tendsto.eventually hj] with q hq hv hw
    apply Subtype.ext
    simp only [Function.comp_apply] at hw
    rw [hw.1,hv (F.zero hq),readOn,F.param_read hq]
  obtain ⟨U,hu,hU⟩ := chart_of_germ (L ∘ F.readOn) he hk
  exact ⟨j,U,hu,hU,hp',he.mono fun _ h => h.2.2⟩

end Frame

/-- A two-dimensional complex chart through every point, with analytic
transition maps supplied by `Chart.transition`. -/
theorem atlas (h : Good s) (p : Surface s) :
    ∃ (U : Set CPhase) (j : CPhase → Surface s) (u : CPhase), u ∈ U ∧ Chart U j ∧ j u = p := by
  obtain ⟨F,hF⟩ := Frame.frame_at p.val
  have hp : F.sees p.val := hF ▸ F.sees_param 0
  obtain ⟨L,hL⟩ := supplement (F.full_rank h (F.zero hp))
  obtain ⟨j,U,hu,hj,he,_⟩ := F.chart hp hL
  exact ⟨U,j,_,hu,hj,he⟩

theorem local_open (h : Good s) {p : Surface s} {V : Set (Surface s)} (hV : V ∈ 𝓝 p) :
    ∃ U ∈ 𝓝 p, U ⊆ V ∧ IsOpen U ∧ IsPreconnected U := by
  obtain ⟨D,j,u,hu,hj,rfl⟩ := atlas h p
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hj.domain.mem_nhds hu) ((hj.analytic u hu).cont.preimage_mem_nhds hV))
  have hs := Subset.trans hb inter_subset_left
  have hc : ContinuousOn j (Metric.ball u r) := fun w hw =>
    (hj.analytic _ (hs hw)).cont.continuousWithinAt
  refine ⟨j '' Metric.ball u r,?_,image_subset_iff.mpr (Subset.trans hb inter_subset_right),?_,
    (convex_ball u r).isPreconnected.image j hc⟩
  · rw [← hj.map_nhds hu]
    exact image_mem_map (Metric.ball_mem_nhds _ hr)
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨w,hw,rfl⟩
    rw [← hj.map_nhds (hs hw)]
    exact image_mem_map (Metric.isOpen_ball.mem_nhds hw)

theorem component_open (h : Good s) {V : Set (Surface s)} (ho : IsOpen V) (p : Surface s) :
    IsOpen (connectedComponentIn V p) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  obtain ⟨U,hU,hU',_,hc⟩ := local_open h (ho.mem_nhds (connectedComponentIn_subset V p hq))
  rw [connectedComponentIn_eq hq]
  exact mem_of_superset hU (hc.subset_connectedComponentIn (mem_of_mem_nhds hU) hU')

end K3HermanRings.Geometry
end
