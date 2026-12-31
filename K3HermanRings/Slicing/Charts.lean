module

public import K3HermanRings.Slicing.Mass
import Mathlib.Tactic

/-!
# Small source charts

Every sufficiently small closed Bowen ball is contained in an
inner bidisc. On the doubled bidisc the initial affine coordinates
are in the prescribed window.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Slicing

open Metric Filter Set Calculus Reparam MeasureTheory Projective Geometry
  Penteract Deck K3HermanRings.Lattice Orbit
open scoped Topology

variable {s : Param} {j : CPhase → Surface s} {U : Set CPhase}
  {p : Surface s} {L δ ε : ℝ} {k m : ℕ}

theorem reparam (hj : Chart U j) (x : CPhase) {a : ℂ} (ha : a ≠ 0) :
    Chart ((fun v => x + a • v) ⁻¹' U) (fun v => j (x + a • v)) := by
  let F (v : CPhase) := x + a • v
  let G (w : CPhase) := a⁻¹ • (w-x)
  have he : Function.LeftInverse G F := fun v => by simp [G,F,ha]
  have hr : Function.RightInverse G F := fun v => by simp [G,F,ha]
  have hf (z) : AnalyticAt ℂ F z :=
    (show Differentiable ℂ F by unfold F; fun_prop).differentiableOn.analyticOnNhd_of_finiteDimensional
      isOpen_univ _ (mem_univ _)
  have hg (z) : AnalyticAt ℂ G z :=
    (show Differentiable ℂ G by unfold G; fun_prop).differentiableOn.analyticOnNhd_of_finiteDimensional
      isOpen_univ _ (mem_univ _)
  refine ⟨hj.domain.preimage (continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt),
    fun _ hu _ hv h => he.injective (hj.inj hu hv h),fun v hv => HolAt.pre (hf v) (hj.analytic _ hv),?_⟩
  intro v hv
  obtain ⟨Q,hQ,hq,hq'⟩ := hj.inverse (F v) hv
  refine ⟨G ∘ Q,?_,by rw [Function.comp_apply,hq,he v],?_⟩
  · intro w hw
    obtain ⟨g,hg',he'⟩ := hQ hw
    exact ⟨G ∘ g,(hg _).comp hg',he'.mono fun y hy q hq => congrArg G (hy _ hq)⟩
  · filter_upwards [hq'] with q h
    change j (F (G (Q q))) = q
    rwa [hr _]

theorem small_chart (h : Good s) (he : 0 < ε) (p : Surface s) :
    ∃ U j, Chart U j ∧ bi 2 ⊆ U ∧ j 0 = p ∧ ∀ y ∈ bi 2, dist (j y) p < ε := by
  obtain ⟨V,g,x,hx,hg,rfl⟩ := atlas h p
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hg.domain.mem_nhds hx) ((hg.analytic x hx).cont.preimage_mem_nhds (ball_mem_nhds _ he)))
  let a : ℂ := (r/2 : ℝ)
  have ha : a ≠ 0 := by unfold a; exact_mod_cast (half_pos hr).ne'
  have hb (z) (hz : z ∈ bi 2) : x + a • z ∈ closedBall x r := by
    have hn : ‖z‖ ≤ 2 := by simpa [bi] using hz
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul]
    have he' : ‖a‖ = r/2 := by unfold a; rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    rw [he']
    nlinarith
  exact ⟨_,_,reparam hg x ha,fun z hz => (hs (hb z hz)).1,by simp,
    fun z hz => mem_ball.mp (hs (hb z hz)).2⟩

theorem charts (h : Good s) (he : 0 < ε) :
    ∃ η > 0, η < ε ∧ ∀ p : Surface s, ∃ U j, Chart U j ∧ bi 2 ⊆ U ∧
      closedBall p η ⊆ j '' bi 1 ∧ ∀ y ∈ bi 2, dist (j y) p < ε := by
  choose V g hg hv hz hsmall using small_chart h (half_pos he)
  have hi (q : Surface s) : g q '' bi 1 ∈ 𝓝 q := by
    have h₀ : (0 : CPhase) ∈ V q := hv q (mem_closedBall_self (by norm_num))
    have hh : g q '' bi 1 ∈ Filter.map (g q) (𝓝 0) := image_mem_map (closedBall_mem_nhds _ one_pos)
    rw [(hg q).map_nhds h₀,hz q] at hh
    exact hh
  have hc : (univ : Set (Surface s)) ⊆ ⋃ q, interior (g q '' bi 1) :=
    fun p _ => mem_iUnion.mpr ⟨p,mem_interior_iff_mem_nhds.mpr (hi p)⟩
  obtain ⟨a,ha,ha'⟩ := lebesgue_number_lemma_of_metric isCompact_univ (fun _ => isOpen_interior) hc
  let η := min (a/2) (ε/2)
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η,hη,(min_le_right _ _).trans_lt (half_lt_self he),fun p => ?_⟩
  obtain ⟨q,hq⟩ := ha' p (mem_univ p)
  have hs : closedBall p η ⊆ g q '' bi 1 := (closedBall_subset_ball
    ((min_le_left _ _).trans_lt (half_lt_self ha))).trans (hq.trans interior_subset)
  obtain ⟨x,hx,he'⟩ := hs (mem_closedBall_self hη.le)
  refine ⟨_,_,hg q,hv q,hs,fun y hy => ?_⟩
  have hx' := hsmall q x (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 2) hx)
  rw [he',dist_comm] at hx'
  linarith [hsmall q y hy,dist_triangle (g q y) q p]

end K3HermanRings.Slicing
end
