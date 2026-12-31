module

public import K3HermanRings.Wedge.Probability
import Mathlib.Tactic

/-! # Cesàro averages along antidiagonals of a bounded array -/

@[expose] public noncomputable section

namespace K3HermanRings.Wedge

open Projective Geometry Model Penteract Deck Intersection Pencil Set Filter MeasureTheory
  K3HermanRings.Lattice Volume Green K3HermanRings.Maximal
open scoped Topology Real ContDiff



open Finset

def start (B : ℝ) (k n : ℕ) := if n < k then B else 0

theorem start_sum {B : ℝ} (hb : 0 ≤ B) (k n : ℕ) :
    ∑ j ∈ range n, start B k j ≤ k * B := by
  unfold start
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hb
  simpa using Finset.card_le_card (show (range n).filter (· < k) ⊆ range k from
    fun _ hx => mem_range.mpr (mem_filter.mp hx).2)

theorem diagonal {f : ℕ → ℕ → ℝ} {L B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ n m, |f n m| ≤ B)
    (ht : Tendsto (fun j : ℕ × ℕ => f j.1 j.2) atTop (𝓝 L)) :
    Tendsto (fun N => ((N+1:ℕ):ℝ)⁻¹ * ∑ j ∈ range (N+1), f (N-j) j) atTop (𝓝 L) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨⟨a,b⟩,hh⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 ht (ε/2) (by positivity))
  let C := B+|L|
  have hc : 0 ≤ C := by unfold C; positivity
  have hr := (tendsto_const_div_atTop_nhds_zero_nat ((a:ℝ)*C+b*C)).comp
    (tendsto_add_atTop_nat 1)
  filter_upwards [hr.eventually (gt_mem_nhds (half_pos hε))] with N hN
  change ((a:ℝ)*C+b*C)/↑(N+1:ℕ) < ε/2 at hN
  have hp : 0 < ((N+1:ℕ):ℝ) := by positivity
  have hl : ((N+1:ℕ):ℝ)⁻¹ * ∑ _j ∈ range (N+1), L = L := by
    rw [sum_const,card_range,nsmul_eq_mul,inv_mul_cancel_left₀ hp.ne']
  rw [Real.dist_eq]
  conv_lhs => rhs; rw [← hl]
  rw [← mul_sub,← sum_sub_distrib,abs_mul,
    abs_of_pos (inv_pos.mpr hp),inv_mul_lt_iff₀ hp]
  apply (abs_sum_le_sum_abs _ _).trans_lt
  have hu (j : ℕ) :
      |f (N-j) j-L| ≤ ε/2 + start C a (N-j) + start C b j := by
    have h₁ := (abs_sub _ L).trans (add_le_add (hb (N-j) j) (le_refl |L|))
    change |f (N-j) j - L| ≤ C at h₁
    by_cases hj : N-j < a
    · rw [start,ite_eq_left hj]
      have : 0 ≤ start C b j := by unfold start; split <;> first | exact hc | exact le_rfl
      linarith
    rw [start,ite_eq_right hj,add_zero,start]
    split
    · linarith
    next hk =>
      rw [add_zero]
      simpa only [Real.dist_eq] using
        (hh (N-j,j) ⟨le_of_not_gt hj,le_of_not_gt hk⟩).le
  refine (sum_le_sum (fun j _ => hu j)).trans_lt ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    show ∑ j ∈ range (N+1), start C a (N-j) = ∑ j ∈ range (N+1), start C a j
      from sum_range_reflect (start C a) (N+1)]
  linarith [start_sum hc a (N+1),start_sum hc b (N+1),(div_lt_iff₀ hp).mp hN]

end K3HermanRings.Wedge
end
