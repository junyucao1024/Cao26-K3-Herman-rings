module

public import K3HermanRings.Wedge.Pairing
import Mathlib.Tactic

/-! # Uniform estimates for changing one exponent -/

@[expose] public noncomputable section

namespace K3HermanRings.Wedge

open Projective Geometry Model Penteract Deck Intersection Pencil Set Filter MeasureTheory
  K3HermanRings.Lattice Volume Green K3HermanRings.Maximal
open scoped Topology Real ContDiff

variable {s : Param}

variable (h : Good s) (d : Bool) (n m k : ℕ) (A : C(Surface s,ℝ)) (ha : Smooth A)

theorem test_diff {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ p, |testTrace h d m ha p| ≤ C * density h d 0 m p)
    (B D : C(Surface s,ℝ)) :
    |test h d m ha B - test h d m ha D| ≤ ‖B-D‖ * C * (24*π^2) := by
  have hi (B : C(Surface s,ℝ)) :
      Integrable (fun p => B p * testTrace h d m ha p) (area h) :=
    integrable h (B.continuous.mul (cont_trace h d m ha))
  unfold test
  rw [← integral_sub (hi B) (hi D)]
  simp only [← sub_mul]
  refine estimate h d 0 m (by positivity) ((B-D).continuous.mul (cont_trace _ _ _ _)) ?_
  intro p
  rw [abs_mul,mul_assoc]
  exact mul_le_mul ((B-D).norm_coe_le_norm p) (he p) (abs_nonneg _) (norm_nonneg _)

def changeBound (h : Good s) (d : Bool) (A : C(Surface s,ℝ)) (C : ℝ) (n k : ℕ) :=
  |Green.weight n - Green.weight k| * (‖A‖ * (24 * π^2) + ‖A‖ * (24 * π^2)) +
    ‖potentialC h d n - potentialC h d k‖ * C * (24 * π^2)

include ha in
theorem comparison :
    ∃ C, ∀ n k m, |pair h d n m A - pair h d k m A| ≤ changeBound h d A C n k := by
  obtain ⟨C,hc,he⟩ := bound h d ha
  refine ⟨C,fun n k m => ?_⟩
  rw [pair_split h d n m ha,pair_split h d k m ha]
  let a := pair h d 1 m A
  let b := pair h d 0 m A
  have eqn (x y r t : ℝ) :
      (1-x)*b+x*a+r - ((1-y)*b+y*a+t) = (x-y)*(a-b)+(r-t) := by ring
  rw [eqn]
  refine (abs_add_le _ _).trans (add_le_add ?_
    (test_diff h d m A ha hc (he m) (potentialC h d n) (potentialC h d k)))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub a b).trans
    (add_le_add (pair_bound h d 1 m A) (pair_bound h d 0 m A))) (abs_nonneg _)

theorem fst_top : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop :=
  tendsto_atTop.2 fun n => (eventually_ge_atTop (n,0)).mono fun _ h => h.1

theorem snd_top : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop :=
  tendsto_atTop.2 fun n => (eventually_ge_atTop (0,n)).mono fun _ h => h.2

theorem bound_limit (C : ℝ) :
    Tendsto (fun j : ℕ × ℕ => changeBound h d A C j.1 j.2) atTop (𝓝 0) := by
  have hw := ((weight_limit.comp fst_top).sub (weight_limit.comp snd_top)).abs
  have hu := potential_limit h d
  have hv := ((hu.comp fst_top).sub (hu.comp snd_top)).norm
  simpa [changeBound,Function.comp_def] using
    (hw.mul_const (‖A‖ * (24 * π^2) + ‖A‖ * (24 * π^2))).add
      ((hv.mul_const C).mul_const (24 * π^2))

include ha in
theorem tail {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N, ∀ m, |pair h d n m A - pair h d k m A| < ε := by
  obtain ⟨C,hc⟩ := comparison h d A ha
  obtain ⟨⟨a,b⟩,he⟩ := eventually_atTop.1 ((bound_limit h d A C).eventually (gt_mem_nhds hε))
  exact ⟨max a b,fun n hn k hk m => (hc n k m).trans_lt
    (he (n,k) ⟨(le_max_left _ _).trans hn,(le_max_right _ _).trans hk⟩)⟩

end K3HermanRings.Wedge
end
