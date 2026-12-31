module

public import K3HermanRings.Orbit.Sublevel
import Mathlib.Tactic

/-! # Comparing Euclidean area on a sublevel set and global orbit graph area -/

public noncomputable section

namespace K3HermanRings.Orbit

open Projective Intersection Metric Set Filter K3HermanRings.Lattice Penteract Monotonicity
  MeasureTheory Calculus
open scoped Topology

variable {s : Param} {j : CPhase → Surface s} {U : Set CPhase}
  {ι : Type} [Fintype ι] {P : ι → Pencil s} {b : ι → Digit} {p : Surface s} {r : ℝ}

theorem density_lb {w : ℂ} (hw : ‖w‖ ≤ 2) : 1 ≤ 25 * density w := by
  rw [density,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
  calc
    _ ≤ (1 + (2:ℝ)^2)^2 := by gcongr
    _ = _ := by norm_num

theorem weight_content (h : Good s) (hr : 0 < r) (hr' : r ≤ 1) (hp : inside P b p)
    (hj : Chart U j) {x} (hx : x ∈ U) (hq : j x ∈ chunk P b p r) :
    weight (centered P b p j) x ≤ 625 * (‖Residue.omega j x‖^2 * content h P (j x)) := by
  unfold weight content
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => ?_
  rw [Pencil.mixed_eq h _ _ hj hx (hq.1 i) (hq.1 l),cross,centered_jac]
  have hi := density_lb (chunk_bound hr hr' hp hq i)
  have hl := density_lb (chunk_bound hr hr' hp hq l)
  have hm : 1 ≤ 625 * (density ((P i).localFun j (b i) x) * density ((P l).localFun j (b l) x)) := by
    change 1 ≤ 25 * density ((P i).localFun j (b i) x) at hi
    change 1 ≤ 25 * density ((P l).localFun j (b l) x) at hl
    nlinarith [mul_le_mul hi hl one_pos.le (one_pos.le.trans hi)]
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) hm

theorem chunk_mass (h : Good s) (hr : 0 < r) (hr' : r ≤ 1) (hp : inside P b p)
    (hj : Chart U j) {x} (hx : x ∈ U) (he : j x = p)
    (hs : chunk P b p r ⊆ j '' U)
    (hm : ∃ i l, jac (centered P b p j i) (centered P b p j l) x ≠ 0) :
    (r^2)^2 * unitVolume ≤ 3240000 * (Fintype.card ι : ℝ)^2 *
      ∫ q in chunk P b p r, content h P q ∂Volume.area h := by
  subst p
  obtain ⟨V,K,patch,hv,hxv,hi⟩ := chart_chunk h hr hr' hp hj hs
  have hku := patch.subset.trans hv
  have hl := patch.mass (hxv x hx hp.valid) (centered_zero P b j x) hm
  have hI : IntegrableOn (weight (centered P b (j x) j)) K :=
    ContinuousOn.integrableOn_compact patch.compact fun y hy =>
      (cont_weight (patch.analytic _ hy)).continuousWithinAt
  have hJ : IntegrableOn (fun y => ‖Residue.omega j y‖^2 * content h P (j y)) K :=
    ContinuousOn.integrableOn_compact patch.compact fun y hy =>
      (((Residue.analytic h hj (hku hy)).continuousAt.norm.pow 2).mul
        ((content_cont h P).continuousAt.comp (hj.analytic y (hku hy)).cont)).continuousWithinAt
  apply hl.trans
  rw [← hi,Volume.image_integral_real h hj patch.compact.measurableSet hku
      (content_cont _ _).continuousOn]
  rw [show (3240000:ℝ) * (Fintype.card ι : ℝ)^2 =
      5184 * (Fintype.card ι : ℝ)^2 * 625 by ring,mul_assoc _ 625]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← integral_const_mul]
  refine setIntegral_mono_on hI (hJ.const_mul _) patch.compact.measurableSet fun y hy =>
    weight_content h hr hr' hp hj (hku hy) ?_
  rw [← hi]
  exact mem_image_of_mem _ hy

end K3HermanRings.Orbit
end
