module

public import K3HermanRings.Reparam.Block
import Mathlib.Tactic

/-! # Successive refinements over an orbit segment -/

public noncomputable section

namespace K3HermanRings.Reparam

open Metric Set Filter K3HermanRings.Lattice Orbit Projective Penteract Deck Intersection
open scoped Topology

variable {s : Param} {L δ ε : ℝ} {d m : ℕ} {F : Surface s → Surface s}
  {p : Surface s} {c : ℂ → Surface s}

theorem Block.disks (h : Block F L d m δ ε) (hc : Curve F c)
    (hi : ∀ z ∈ unit.outer, near p (c z) δ) (n : ℕ) :
    ∃ S : Finset Disk, (S.card : ℝ) ≤ cost d m L ^ n ∧
      (∀ z ∈ unit.inner, c z ∈ bowen F ε (d*m*n+1) p → ∃ D ∈ S, z ∈ D.inner) ∧
      ∀ D ∈ S, Controlled F c p (allowance d * δ) (d*m*n) D := by
  classical
  induction n with
  | zero =>
    refine ⟨{unit},by simp,fun _ hz _ => ⟨unit,by simp,hz⟩,?_⟩
    simp only [Finset.mem_singleton,mul_zero,forall_eq]
    exact ⟨Subset.rfl,fun z hz => (hi z hz).mono
      (le_mul_of_one_le_left h.scale.le (allowance_pos _).le)⟩
  | succ n ih =>
    obtain ⟨S,hS,hcS,hgS⟩ := ih
    choose! R hR hv hg using fun D (hD : D ∈ S) => h.refine_disk hc (hgS D hD)
    rw [Nat.mul_succ,add_comm (d*m*n)]
    refine ⟨S.biUnion R,?_,?_,?_⟩
    · calc
        _ ≤ (∑ D ∈ S, ((R D).card:ℝ)) := by exact_mod_cast (Finset.card_biUnion_le
            (s := S) (t := R))
        _ ≤ ∑ _ ∈ S, cost d m L := Finset.sum_le_sum hR
        _ = (S.card:ℝ) * cost d m L := by simp
        _ ≤ cost d m L ^ (n+1) := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right hS (cost_pos h.bound.large _ _).le
    · intro z hz hb
      obtain ⟨D,hD,hzD⟩ := hcS z hz fun k hk => hb k (by omega)
      obtain ⟨E,hE,hzE⟩ := hv D hD z hzD (hb _ (Nat.lt_succ_self _))
      exact ⟨E,Finset.mem_biUnion.mpr ⟨D,hD,hE⟩,hzE⟩
    · intro E hE
      obtain ⟨D,hD,hDE⟩ := Finset.mem_biUnion.mp hE
      exact hg D hD E hDE

theorem derivative_bound {D : Disk} {f : ℂ → ℂ} {z w : ℂ} {A : ℝ}
    (hf : ∀ u ∈ D.outer, AnalyticAt ℂ f u) (hb : ∀ u ∈ D.outer, ‖f u - w‖ ≤ A)
    (hz : z ∈ D.inner) :
    ‖deriv f z‖ ≤ A / D.r := by
  have hs : closedBall z D.r ⊆ D.outer :=
    closedBall_subset_closedBall' (by linarith [mem_closedBall.mp hz])
  have h₁ : DifferentiableOn ℂ (fun u => f u - w) (closedBall z D.r) :=
    fun u hu => ((hf _ (hs hu)).sub analyticAt_const).differentiableAt.differentiableWithinAt
  have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le D.pos
    (h₁.mono closure_ball_subset_closedBall).diffContOnCl
    (fun u hu => hb _ (hs (sphere_subset_closedBall hu)))
  simpa only [deriv_sub_const] using hh

theorem Controlled.bound {A : ℝ} {n : ℕ} {D : Disk} (h : Controlled F c p A n D)
    (hc : Curve F c) {z} (hz : z ∈ D.inner) (i : Ax) :
    ‖deriv (fun u => read (Orbit.select (F^[n] p)) (F^[n] (c u)) i) z‖ ≤ A / D.r :=
  derivative_bound (w := read (Orbit.select (F^[n] p)) (F^[n] p) i)
    (fun u hu => hc _ _ (h.1 hu) _ (h.2 u hu).1 i) (fun u hu => (h.2 u hu).le i) hz

end K3HermanRings.Reparam
end
