module

public import K3HermanRings.Penteract.Pencil
public import K3HermanRings.Phase.Basic
import Mathlib.Tactic

/-! # One direction and one transverse radius for an entire phase disk -/

public noncomputable section

namespace K3HermanRings.Penteract

open Set Filter Metric
open scoped Topology

theorem uniform_ball {c : Phase → Param} {B : Set Phase} (ho : IsOpen B)
    (hc : ContinuousOn c B) {x₀ : Phase} (hx₀ : x₀ ∈ B) (hx : ¬ Good (c x₀)) :
    ∃ v : Param, v ≠ 0 ∧ ∃ x : Phase, ∃ δ > (0:ℝ), closedBall x δ ⊆ B ∧
      ∀ b ∈ closedBall x δ, ∀ l : ℝ, l ≠ 0 → |l| ≤ δ → Good (pencil c v l b) := by
  obtain ⟨v,hv,x,h⟩ := uniform_pencil hc.domRestrict ⟨x₀,hx₀⟩ hx
  have hh : ∀ᶠ z : ℝ × Phase in 𝓝 (0,x.val), z.2 ∈ B ∧
      (z.1 ≠ 0 → Good (pencil c v z.1 z.2)) := by
    have he := (Topology.IsOpenEmbedding.id (X := ℝ)).prodMap ho.isOpenEmbedding_subtypeVal
    have hm : map (Prod.map id (Subtype.val (p := fun y => y ∈ B))) (𝓝 ((0:ℝ),x)) =
        𝓝 ((0:ℝ),x.val) := he.map_nhds_eq _
    rw [← hm, eventually_map]
    exact h.mono fun z hz => ⟨z.2.property,hz⟩
  obtain ⟨δ,hδ,hs⟩ := nhds_basis_closedBall.eventually_iff.mp hh
  have hb {b : Phase} (h : b ∈ closedBall x.val δ) (l : ℝ) (hl : |l| ≤ δ) :
      (l,b) ∈ closedBall ((0:ℝ),x.val) δ := by
    rw [mem_closedBall,Prod.dist_eq,max_le_iff]
    exact ⟨by simpa using hl, h⟩
  refine ⟨v,hv,x.val,δ,hδ,fun b h => (hs (hb h 0 (by simpa using hδ.le))).1,?_⟩
  intro b h l hn hl
  exact (hs (hb h l hl)).2 hn

end K3HermanRings.Penteract
end
