module

public import K3HermanRings.Herman.Counterterm
public import K3HermanRings.Phase.Persistence
public import K3HermanRings.Strip.Families
import Mathlib.Tactic

/-!
# Eliminating the correction by a two-parameter phase adjustment

The phase parameter is in turns. The smoothing parameter comes first.
An arbitrary local condition can be retained during the adjustment.
-/

public noncomputable section

namespace K3HermanRings.Herman

open Filter Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {x : X} {r ρ γ : ℝ} {a : Phase}

theorem nearby_input {p : X → Field2} (hp : ∀ᶠ y in 𝓝 x, Slice r p y)
    (h₀ : ∀ z ∈ Strip r, p x z = 0)
    (hr : 2 * ρ < r) (hρ : 0 < ρ) (h₁ : ρ ≤ 1) (ha : DC γ a) (hg : 0 < γ) :
    ∀ᶠ y in 𝓝 x, Input ρ γ a (p y) := by
  have he := budget_pos hg (show 0 < ρ / 16 by positivity)
  filter_upwards [hp,uniform_difference hp hr he] with y hy hb
  have hs := hy.mono hr.le
  refine ⟨hρ,h₁,hg,ha,hs.regular,hs.real,?_⟩
  intro z hz
  simpa only [Pi.sub_apply, h₀ _ (strip_mono hr.le hz), sub_zero] using hb z hz

theorem counter_continuous {p : X → Field2} (hp : ∀ᶠ y in 𝓝 x, Slice r p y)
    (hI : ∀ᶠ y in 𝓝 x, Input ρ γ a (p y)) (hr : 2 * ρ < r) :
    ContinuousAt (fun y => counter ρ a (p y)) x := by
  rw [Metric.continuousAt_iff']
  intro ε he
  have hx := hI.self_of_nhds
  filter_upwards [hI, uniform_difference hp hr (show 0 < ε/3 by positivity)] with y hy hb
  rw [dist_eq_norm]
  exact (counter_lipschitz hx hy (fun x => hb _ (cpx_mem (by linarith [hx.pos]) x))).trans_lt
    (by linarith)

theorem counter_is_shift {p : Field2} (hI : Input ρ γ a p) (b : Phase)
    (h : ∀ x : Phase, p (cpx x) = cpx (b - a)) : counter ρ a p = b - a := by
  obtain ⟨u,hu⟩ := hI.solve
  have he := compare_counterterms hu (rigid_solution hI.pos a (b-a)) hI.pos
    (ε := 0) (fun x => by rw [h,sub_self,norm_zero])
  rwa [← cpx_sub, norm_cpx, mul_zero, norm_le_zero_iff, sub_eq_zero] at he

/-- The dynamical input for a smoothing with prescribed rotation.
The local constraint can require the new parameter to lie on the good pencil. -/
theorem select {p : ℝ × Phase → Field2} {P : ℝ × Phase → Prop}
    (hr : 0 < r) (ha : DC γ a) (hg : 0 < γ)
    (hp : ∀ᶠ y in 𝓝 ((0:ℝ),a), Slice r p y)
    (hrot : ∀ᶠ b in 𝓝 a, ∀ z ∈ Strip r, p (0,b) z = cpx (b - a))
    (hP : ∀ᶠ y in 𝓝 ((0:ℝ),a), P y) :
    ∃ ρ : ℝ, 0 < ρ ∧ 2 * ρ < r ∧
      ∀ᶠ l : ℝ in 𝓝 0, ∃ b, P (l,b) ∧ ∃ u : Field2, Solution ρ a (p (l,b)) u 0 := by
  let ρ := min (r/4) 1
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hs : 2 * ρ < r := by unfold ρ; linarith [min_le_left (r/4) (1:ℝ)]
  have h₀ : ∀ z ∈ Strip r, p (0,a) z = 0 := by
    intro z hz
    rw [hrot.self_of_nhds z hz, sub_self, cpx_zero]
  have hI := nearby_input hp h₀ hs hρ (min_le_right _ _) ha hg
  let θ := fun y => counter ρ a (p y)
  have hc : ∀ᶠ y in 𝓝 ((0:ℝ),a), ContinuousAt θ y := by
    filter_upwards [eventually_eventually_nhds.mpr hp, eventually_eventually_nhds.mpr hI]
      with y hpy hIy
    exact counter_continuous hpy hIy hs
  have heq : (fun b => θ (0,b)) =ᶠ[𝓝 a] fun b => b-a := by
    filter_upwards [hrot,(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hI]
      with b hb hIb
    exact counter_is_shift hIb b (fun x => hb _ (cpx_mem hr x))
  have hθ : θ (0,a) = 0 := heq.self_of_nhds.trans (sub_self _)
  have hd : HasFDerivAt (fun b => θ (0,b))
      (ContinuousLinearMap.id ℝ Phase) a :=
    ((hasFDerivAt_id (𝕜 := ℝ) a).sub_const a).congr_of_eventuallyEq heq
  refine ⟨ρ,hρ,hs,?_⟩
  filter_upwards [zero_persistence hc (hP.and hI) hθ (ContinuousLinearEquiv.refl ℝ Phase) hd]
    with l hl
  obtain ⟨b,⟨hb,hIb⟩,hte⟩ := hl
  exact ⟨b,hb,hIb.conjugate hte⟩

end K3HermanRings.Herman
end
