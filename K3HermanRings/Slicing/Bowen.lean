module

public import K3HermanRings.Slicing.Charts
import Mathlib.Tactic

/-! # The uniform upper estimate on local degree -/

public noncomputable section

namespace K3HermanRings.Slicing

open Metric Filter Set Reparam MeasureTheory Projective Geometry Intersection Pencil
  Penteract Deck K3HermanRings.Lattice Orbit
open scoped Topology

variable {s : Param} {p : Surface s} {L δ ε : ℝ} {d m : ℕ} {h : Good s}

theorem bowen_mass (blk : Block (T h) L d m δ ε) :
    ∃ η > 0, ∀ (n : ℕ) (p : Surface s) (a b : Ax),
      ∫ y in bowen (T h) η (d*m*n+1) p,
        mixed h (H s a) (shift h (↑(d*m*n):ℤ) (H s b)) y ∂Volume.area h ≤
      localCost d δ * cost d m L ^ n := by
  obtain ⟨η,hη,hle,hη'⟩ := charts h blk.pos
  refine ⟨η,hη,?_⟩
  intro n p a b
  obtain ⟨U,j,hj,hu,hs,hc⟩ := hη' p
  let F := T h
  let K := {q | ∀ k < d*m*n+1, dist (F^[k] q) (F^[k] p) ≤ η}
  have hk : IsClosed K := by
    unfold K
    simp only [ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_le ((F.continuous.iterate k).dist continuous_const) continuous_const
  have ht : K ⊆ j '' bi 1 := fun q hq => hs (mem_closedBall.mpr (hq 0 (by omega)))
  let S := bi 1 ∩ j ⁻¹' K
  have ho : IsCompact S := by
    have hjc : ContinuousOn j (bi 1) := fun y hy =>
      (hj.analytic y (hu (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 2) hy))).cont.continuousWithinAt
    exact (isCompact_closedBall _ _).of_isClosed_subset
      (hjc.preimage_isClosed_of_isClosed isClosed_closedBall hk) inter_subset_left
  have he : j '' S = K := by
    ext q
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx.2
    · intro hq
      obtain ⟨x,hx,rfl⟩ := ht hq
      exact ⟨x,⟨hx,hq⟩,rfl⟩
  have hi (y) (hy : y ∈ bi 2) := blk.adapt p (j y) (hc y hy)
  have hv : MapsTo j S (bowen (T h) ε (d*m*n+1) p) :=
    fun _ hy k hk => (hy.2 k hk).trans_lt hle
  have hh := chart_mass blk hj hu hi ho inter_subset_left hv a b
  rw [he] at hh
  exact (setIntegral_mono_set (mixed_integrable h _ _).integrableOn
    (Eventually.of_forall (mixed_nonneg h _ _)) (Eventually.of_forall
      fun _ hy k hk => (hy k hk).le)).trans hh

end K3HermanRings.Slicing
end
