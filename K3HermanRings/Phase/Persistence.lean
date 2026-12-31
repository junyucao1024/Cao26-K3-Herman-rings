module

public import K3HermanRings.Phase.Basic
public import TauCeti.Analysis.Convex.SchauderFixedPoint
import Mathlib.Tactic

/-!
# Persistence of a simple zero

Precondition by the derivative at the zero. On a small closed ball the
resulting fixed-point map takes values strictly inside the ball. A tube
argument makes the inclusion uniform in the transverse parameter.
-/

public noncomputable section

namespace K3HermanRings

open Filter Set Metric
open scoped Topology

variable {x : Phase} {P : ℝ × Phase → Prop}

/-- Fixed points for every sufficiently small transverse parameter.
The additional predicate can impose any local restrictions on the pencil. -/
theorem fixed_persistence {g : ℝ × Phase → Phase}
    (hc : ∀ᶠ z in 𝓝 ((0:ℝ),x), ContinuousAt g z) (hP : ∀ᶠ z in 𝓝 ((0:ℝ),x), P z)
    (hx : g (0,x) = x) (hd : HasFDerivAt (fun y => g (0,y)) (0 : Phase →L[ℝ] Phase) x) :
    ∀ᶠ l : ℝ in 𝓝 0, ∃ y, P (l,y) ∧ g (l,y) = y := by
  have hred : ∀ᶠ y in 𝓝 x, dist (g (0,y)) x ≤ 1/2 * dist y x := by
    simpa [hx, dist_eq_norm] using
      hd.isLittleO.def (by norm_num : (0:ℝ) < 1/2)
  have hnear : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 ((0:ℝ),y), ContinuousAt g z ∧ P z :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
      (eventually_eventually_nhds.mpr (hc.and hP))
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.eventually_iff.mp (hred.and hnear)
  have hK := isCompact_closedBall x r
  have ht : ∀ᶠ l in 𝓝 (0:ℝ), ∀ y ∈ closedBall x r,
      ContinuousAt g (l,y) ∧ P (l,y) ∧ g (l,y) ∈ closedBall x r := by
    apply hK.eventually_forall_of_forall_eventually
    intro y hy
    obtain ⟨h₀,h₁⟩ := hr' hy
    have hm : g (0,y) ∈ ball x r := by
      rw [mem_ball]
      linarith [mem_closedBall.mp hy]
    filter_upwards [h₁, h₁.self_of_nhds.1.preimage_mem_nhds
      (isOpen_ball.mem_nhds hm)] with z hz hmem
    exact ⟨hz.1,hz.2,ball_subset_closedBall hmem⟩
  filter_upwards [ht] with l hl
  let f : Phase → Phase := fun y => g (l,y)
  have hcont : ContinuousOn f (closedBall x r) :=
    fun y hy => ((hl y hy).1.comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl).continuousWithinAt
  have hmaps : MapsTo f (closedBall x r) (closedBall x r) := fun y hy => (hl y hy).2.2
  obtain ⟨y,hy,hf⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    isClosed_closedBall (convex_closedBall x r) (nonempty_closedBall.mpr hr.le)
    hcont hmaps (hK.of_isClosed_subset isClosed_closure
      (closure_minimal hmaps.image_subset hK.isClosed))
  exact ⟨y,(hl y hy).2.1,hf⟩

/-- The phase-selection lemma needs differentiability only at the original zero. -/
theorem zero_persistence {θ : ℝ × Phase → Phase}
    (hc : ∀ᶠ z in 𝓝 ((0:ℝ),x), ContinuousAt θ z) (hP : ∀ᶠ z in 𝓝 ((0:ℝ),x), P z)
    (hx : θ (0,x) = 0) (L : Phase ≃L[ℝ] Phase)
    (hd : HasFDerivAt (fun y => θ (0,y)) (L : Phase →L[ℝ] Phase) x) :
    ∀ᶠ l : ℝ in 𝓝 0, ∃ y, P (l,y) ∧ θ (l,y) = 0 := by
  let g : ℝ × Phase → Phase := fun z => z.2 - L.symm (θ z)
  have hgc : ∀ᶠ z in 𝓝 ((0:ℝ),x), ContinuousAt g z :=
    hc.mono fun z hz => continuousAt_snd.sub (L.symm.continuousAt.comp hz)
  have hdg : HasFDerivAt (fun y => g (0,y)) (0 : Phase →L[ℝ] Phase) x := by
    have hh := (hasFDerivAt_id (𝕜 := ℝ) x).sub (L.symm.hasFDerivAt.comp x hd)
    have hzero : ContinuousLinearMap.id ℝ Phase -
        (L.symm : Phase →L[ℝ] Phase).comp (L : Phase →L[ℝ] Phase) = 0 := by
      ext y i
      simp
    rw [hzero] at hh
    exact hh
  have hg : g (0,x) = x := by simp [g,hx]
  filter_upwards [fixed_persistence hgc hP hg hdg] with l hl
  obtain ⟨y,hy,h⟩ := hl
  exact ⟨y,hy,by simpa [g] using h⟩

end K3HermanRings
end
