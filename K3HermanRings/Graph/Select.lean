module

public import K3HermanRings.Graph.Return
public import K3HermanRings.Herman.Selection
public import K3HermanRings.Phase.Density
import Mathlib.Tactic

/-!
# Simultaneous phase selection and smoothing

The frequency and strip width are fixed before selecting a nonzero
smoothing parameter. The direction of the pencil is fixed even before
the Diophantine choice.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Graph

open Model Penteract Set Metric Filter
open scoped Topology

structure Selected where
  S : Family
  p : Params
  ρ : ℝ
  u : Field2
  γ : ℝ
  regular : S.Ready p
  nonzero : p.1 ≠ 0
  good : Good (smooth S.v p)
  gamma : 0 < γ
  dc : DC γ S.a
  width : 0 < ρ
  small : 2 * ρ < 1
  solution : Herman.Solution ρ S.a (S.perturb p) u 0

theorem prescribed {v : Param} {x : Phase} {δ : ℝ}
    (hw : closedBall x δ ⊆ window)
    (hg : ∀ b ∈ closedBall x δ, ∀ l : ℝ, l ≠ 0 → |l| ≤ δ → Good (smooth v (l,b)))
    {a : Phase} (ha : a ∈ ball x δ) {γ : ℝ} (hγ : 0 < γ) (hd : DC γ a)
    {V : Set Phase} (hV : V ∈ 𝓝 a) :
    ∃ S : Family, S.v = v ∧ S.a = a ∧ ∃ ρ > (0:ℝ), 2 * ρ < 1 ∧
      ∀ᶠ l : ℝ in 𝓝[≠] 0, ∃ b ∈ V, S.Ready (l,b) ∧ Good (smooth S.v (l,b)) ∧
        ∃ u, Herman.Solution ρ S.a (S.perturb (l,b)) u 0 := by
  have hδ := pos_of_mem_ball ha
  have hh := hw (ball_subset_closedBall ha)
  obtain ⟨S,rfl,rfl,hR,hC⟩ := Family.prepare v hh
  let P (p : Params) := S.Ready p ∧ p.2 ∈ V ∧ p.2 ∈ ball x δ ∧ |p.1| < δ
  have hP : ∀ᶠ p in 𝓝 ((0:ℝ),S.a), P p := by
    have hb : ∀ᶠ p : Params in 𝓝 (0,S.a), p.2 ∈ ball x δ :=
      continuousAt_snd.preimage_mem_nhds (isOpen_ball.mem_nhds ha)
    have hl : ∀ᶠ p : Params in 𝓝 (0,S.a), |p.1| < δ :=
      continuousAt_fst.abs.preimage_mem_nhds (gt_mem_nhds (by simpa))
    have hv : ∀ᶠ p : Params in 𝓝 (0,S.a), p.2 ∈ V :=
      continuousAt_snd.preimage_mem_nhds hV
    exact hR.and (hv.and (hb.and hl))
  obtain ⟨ρ,hρ,hr,h⟩ := Herman.select (p := S.perturb) (by norm_num : (0:ℝ) < 1)
    hd hγ (hR.mono fun _ hr => hr.slice) hC hP
  refine ⟨S,rfl,rfl,ρ,hρ,hr,?_⟩
  filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds] with l hl he
  obtain ⟨b,⟨hp,hbV,hb,hl'⟩,hu⟩ := he
  exact ⟨b,hbV,hp,hg b (ball_subset_closedBall hb) l hl hl'.le,hu⟩

theorem smoothings :
    ∃ S : Family, S.v ≠ 0 ∧ S.a ∈ window ∧
      ∃ γ > (0:ℝ), DC γ S.a ∧ ∃ ρ > (0:ℝ), 2 * ρ < 1 ∧
      ∀ᶠ l : ℝ in 𝓝[≠] 0, ∃ b : Phase, S.Ready (l,b) ∧ Good (smooth S.v (l,b)) ∧
        ∃ u, Herman.Solution ρ S.a (S.perturb (l,b)) u 0 := by
  obtain ⟨v,hv,x,δ,hδ,hw,hg⟩ := good_pencil
  obtain ⟨a,ha,γ,hγ,hd⟩ := choose_DC isOpen_ball (nonempty_ball.mpr hδ : (ball x δ).Nonempty)
  have hh := hw (ball_subset_closedBall ha)
  obtain ⟨S,rfl,rfl,ρ,hρ,hr,h⟩ := prescribed hw hg ha hγ hd univ_mem
  exact ⟨S,hv,hh,γ,hγ,hd,ρ,hρ,hr,by simpa using h⟩

theorem selected : Nonempty Selected := by
  obtain ⟨S,_,_,γ,hγ,hd,ρ,hρ,hr,h⟩ := smoothings
  obtain ⟨l,hl,b,hp,hg,u,hu⟩ := ((eventually_mem_nhdsWithin).and h).exists
  exact ⟨⟨S,(l,b),ρ,u,γ,hp,hl,hg,hγ,hd,hρ,hr,hu⟩⟩

end K3HermanRings.Graph
end
