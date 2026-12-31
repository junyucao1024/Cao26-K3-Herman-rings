/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.Strip.Limits
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.Abel

/- Extracted from KAM.Apost.Limit at b6af80d7, without its Hamiltonian dependencies. -/
public noncomputable section
open Filter Topology
namespace KAM.Apost

variable {α F : Type*} [NormedAddCommGroup F] [CompleteSpace F]

/-- If the successive differences of `f s` on `S` are bounded by a summable sequence `u`, then
`f s` converges uniformly on `S` to `f 0 + ∑' j, (f (j + 1) - f j)`. -/
theorem tendstoUniformlyOn_telescope {f : ℕ → α → F} {S : Set α} {u : ℕ → ℝ}
    (hu : Summable u) (hf : ∀ s, ∀ x ∈ S, ‖f (s + 1) x - f s x‖ ≤ u s) :
    TendstoUniformlyOn f (fun x => f 0 x + ∑' j, (f (j + 1) x - f j x)) atTop S := by
  have h := tendstoUniformlyOn_tsum_nat (f := fun j x => f (j + 1) x - f j x) hu
    (fun j x hx => hf j x hx)
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with N hN x hx
  have hsum : f N x = f 0 x + ∑ j ∈ Finset.range N, (f (j + 1) x - f j x) := by
    rw [Finset.sum_range_sub (fun j => f j x) N]
    abel
  rw [hsum, dist_add_left]
  exact hN x hx

end KAM.Apost
end
