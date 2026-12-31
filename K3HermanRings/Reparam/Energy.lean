module

public import K3HermanRings.Reparam.Iterate
import Mathlib.Tactic

/-!
# Energy along a slice

On each disk the derivative bound has a factor inverse radius.
In complex dimension one its square cancels the area of the disk.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Reparam

open Metric Set Filter K3HermanRings.Lattice Orbit Projective Penteract MeasureTheory
open scoped Topology Real

def cap (A : ℝ) (D : Disk) := D.inner.indicator (fun _ => (A / D.r)^2)

theorem cap_nn (A : ℝ) (D : Disk) (z) : 0 ≤ cap A D z :=
  indicator_nonneg (fun _ _ => sq_nonneg _) _

theorem cap_integrable (A : ℝ) (D : Disk) : Integrable (cap A D) volume :=
  (integrable_indicator_iff D.compact.measurableSet).mpr
    (integrableOn_const D.compact.measure_lt_top.ne)

theorem cap_integral (A : ℝ) (D : Disk) : ∫ z, cap A D z = π * A^2 := by
  have hr := D.pos
  rw [cap,integral_indicator D.compact.measurableSet,setIntegral_const,smul_eq_mul,
    measureReal_def,Disk.inner,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le,ENNReal.coe_toReal]
  change D.r^2 * π * (A / D.r)^2 = _
  field_simp

variable {s : Param} {L δ ε : ℝ} {d m : ℕ} {F : Surface s → Surface s}
  {p : Surface s} {c : ℂ → Surface s}

def terminal (F : Surface s → Surface s) (c : ℂ → Surface s) (p : Surface s)
    (n : ℕ) (i : Ax) (z : ℂ) := read (Orbit.select (F^[n] p)) (F^[n] (c z)) i

theorem Block.energy (h : Block F L d m δ ε) (hc : Curve F c)
    (hi : ∀ z ∈ unit.outer, near p (c z) δ) (n : ℕ) (i : Ax)
    {B : Set ℂ} (hm : MeasurableSet B) (hb : B ⊆ unit.inner)
    (hs : MapsTo c B (bowen F ε (d*m*n+1) p)) :
    IntegrableOn (fun z => ‖deriv (terminal F c p (d*m*n) i) z‖^2) B ∧
      ∫ z in B, ‖deriv (terminal F c p (d*m*n) i) z‖^2 ≤
        cost d m L ^ n * (π * (allowance d * δ)^2) := by
  obtain ⟨S,hS,hcS,hgS⟩ := h.disks hc hi n
  let A := allowance d * δ
  let f := terminal F c p (d*m*n) i
  let g z := ∑ D ∈ S, cap A D z
  have hg : Integrable g volume := integrable_finsetSum _ fun _ _ => cap_integrable _ _
  have hg' (z) : 0 ≤ g z := Finset.sum_nonneg fun _ _ => cap_nn _ _ z
  have hbound (z) (hz : z ∈ B) : ‖deriv f z‖^2 ≤ g z := by
    obtain ⟨D,hD,hzD⟩ := hcS z (hb hz) (hs hz)
    have hh : (A / D.r)^2 = cap A D z := (indicator_of_mem hzD (fun _ => (A / D.r)^2)).symm
    exact (pow_le_pow_left₀ (norm_nonneg _) ((hgS D hD).bound hc hzD i) 2).trans
      (hh.trans_le (Finset.single_le_sum (f := fun E => cap A E z)
        (fun E _ => cap_nn A E z) hD))
  have ha : ∀ᵐ z ∂volume.restrict B, ‖deriv f z‖^2 ≤ g z :=
    (ae_restrict_mem hm).mono hbound
  constructor
  · have hf : ContinuousOn (fun z => ‖deriv f z‖^2) B := by
      intro z hz
      obtain ⟨D,hD,hzD⟩ := hcS z (hb hz) (hs hz)
      have ho := D.inner_outer hzD
      have hv : AnalyticAt ℂ f z := hc _ _ ((hgS D hD).1 ho) _ ((hgS D hD).2 z ho).1 i
      exact (hv.deriv.continuousAt.norm.pow 2).continuousWithinAt
    exact hg.integrableOn.mono' (hf.aestronglyMeasurable hm)
      (ha.mono fun z hz => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hz)
  · apply le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hg.integrableOn ha)
    apply le_trans (setIntegral_le_integral hg (Eventually.of_forall hg'))
    unfold g
    rw [integral_finsetSum _ (fun _ _ => cap_integrable _ _)]
    simp only [cap_integral,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hS (by positivity)

end K3HermanRings.Reparam
end
