module

public import K3HermanRings.Reparam.Step
import Mathlib.Tactic

/-! # Affine rescaling of disks -/

@[expose] public noncomputable section

namespace K3HermanRings.Reparam.Disk

open Metric Set

def map (D : Disk) (z : ℂ) := D.c + D.r*z

theorem analytic (D : Disk) (z : ℂ) : AnalyticAt ℂ D.map z :=
  analyticAt_const.add (analyticAt_const.mul analyticAt_id)

theorem inner_outer (D : Disk) : D.inner ⊆ D.outer :=
  closedBall_subset_closedBall (by linarith [D.pos])

theorem compact (D : Disk) : IsCompact D.inner := isCompact_closedBall _ _

def sub (D E : Disk) : Disk := ⟨D.map E.c,D.r * E.r,mul_pos D.pos E.pos⟩

theorem distance (D : Disk) (z w : ℂ) : dist (D.map z) (D.map w) = D.r * dist z w := by
  rw [map,map,dist_eq_norm,add_sub_add_left_eq_sub,← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg D.pos.le,dist_eq_norm]

theorem onto (D : Disk) : Function.Surjective D.map := by
  intro z
  have hr : (D.r:ℂ) ≠ 0 := by exact_mod_cast D.pos.ne'
  exact ⟨(z-D.c)/D.r,by rw [map,mul_div_cancel₀ _ hr,add_sub_cancel]⟩

theorem map_inner (D E : Disk) : D.map '' E.inner = (D.sub E).inner := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    change dist (D.map z) (D.map E.c) ≤ D.r * E.r
    rw [distance]
    exact mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) D.pos.le
  · intro hy
    obtain ⟨z,rfl⟩ := D.onto y
    change dist (D.map z) (D.map E.c) ≤ D.r * E.r at hy
    rw [distance] at hy
    exact ⟨z,mem_closedBall.mpr (le_of_mul_le_mul_left hy D.pos),rfl⟩

theorem map_outer (D E : Disk) : D.map '' E.outer = (D.sub E).outer := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    change dist (D.map z) (D.map E.c) ≤ 2 * (D.r * E.r)
    rw [distance,mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) D.pos.le
  · intro hy
    obtain ⟨z,rfl⟩ := D.onto y
    change dist (D.map z) (D.map E.c) ≤ 2 * (D.r * E.r) at hy
    rw [distance,mul_left_comm 2] at hy
    exact ⟨z,mem_closedBall.mpr (le_of_mul_le_mul_left hy D.pos),rfl⟩

@[simp] theorem sub_unit (D : Disk) : D.sub unit = D := by simp [sub,unit,map]

theorem outer_map (D : Disk) {z} (hz : z ∈ unit.outer) : D.map z ∈ D.outer := by
  simpa [map_outer] using (mem_image_of_mem D.map hz)

theorem inner_rep (D : Disk) {z} (hz : z ∈ D.inner) : ∃ w ∈ unit.inner, D.map w = z := by
  apply (show z ∈ D.map '' unit.inner → ∃ w ∈ unit.inner, D.map w = z from id)
  rwa [map_inner,sub_unit]

end K3HermanRings.Reparam.Disk
end
