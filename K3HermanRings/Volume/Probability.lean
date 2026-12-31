module

public import K3HermanRings.Volume.Glue
public import K3HermanRings.Residue.Forms
import Mathlib.Tactic

/-! # Finiteness, strict positivity and normalization -/

@[expose] public noncomputable section

namespace K3HermanRings.Volume

open Filter Set MeasureTheory Projective Residue Penteract Geometry Metric
open scoped Topology ENNReal

variable {s : Param} {U S : Set CPhase} {j : CPhase → Surface s}
  {E : Set (Surface s)} (h : Good s)

theorem mass_image (hj : Chart U j) (hS : MeasurableSet S) (hs : S ⊆ U) :
    area h (j '' S) = ∫⁻ u in S, weight j u := (area_spec h).image hj hS hs

include h in
theorem sq_cont (hj : Chart U j) : ContinuousOn (fun u => ‖omega j u‖ ^ 2) U :=
  (show ContinuousOn (omega j) U from fun _ hu =>
    (analytic h hj hu).continuousAt.continuousWithinAt).norm.pow 2

include h in
theorem sq_pos (hj : Chart U j) {u} (hu : u ∈ U) : 0 < ‖omega j u‖^2 :=
  pow_pos (norm_pos_iff.mpr (nonvanishing h hj hu)) _

theorem finite_positive (hj : Chart U j) {u : CPhase} {r : ℝ} (hr : 0 < r)
    (hb : closedBall u r ⊆ U) :
    0 < area h (j '' closedBall u r) ∧ area h (j '' closedBall u r) < ∞ := by
  have hc := isCompact_closedBall u r
  have hn : (closedBall u r).Nonempty := ⟨_,mem_closedBall_self hr.le⟩
  have hf := (sq_cont h hj).mono hb
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn hn hf
  obtain ⟨y,_,hmax⟩ := hc.exists_isMaxOn hn hf
  rw [mass_image h hj measurableSet_closedBall hb]
  constructor
  · have hp : 0 < volume (closedBall u r) := lt_of_lt_of_le
      (isOpen_ball.measure_pos volume (nonempty_ball.mpr hr))
      (measure_mono ball_subset_closedBall)
    refine lt_of_lt_of_le ?_ (setLIntegral_mono' measurableSet_closedBall
      (f := fun _ => weight j x) (fun _ hz => ENNReal.ofReal_le_ofReal (hmin hz)))
    rw [setLIntegral_const]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sq_pos h hj (hb hx))).ne' hp.ne'
  · refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_closedBall
      (g := fun _ => weight j y) (fun _ hz => ENNReal.ofReal_le_ofReal (hmax hz))) ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc.measure_lt_top

theorem local_volume {p : Surface s} (hE : E ∈ 𝓝 p) :
    ∃ W ∈ 𝓝 p, W ⊆ E ∧ 0 < area h W ∧ area h W < ∞ := by
  obtain ⟨D,k,u,hu,hk,rfl⟩ := atlas h p
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hk.domain.mem_nhds hu) ((hk.analytic _ hu).cont.preimage_mem_nhds hE))
  refine ⟨_,?_,image_subset_iff.mpr (hb.trans inter_subset_right),
    finite_positive h hk hr (hb.trans inter_subset_left)⟩
  rw [← hk.map_nhds hu]
  exact image_mem_map (closedBall_mem_nhds _ hr)

instance full_area : (area h).IsOpenPosMeasure where
  open_pos E he := by
    rintro ⟨p,hp⟩
    obtain ⟨W,_,hs,hp',_⟩ := local_volume h (he.mem_nhds hp)
    exact (lt_of_lt_of_le hp' (measure_mono hs)).ne'

instance finite_area : IsFiniteMeasure (area h) := by
  have : IsLocallyFiniteMeasure (area h) := by
    constructor
    intro p
    obtain ⟨W,hw,_,_,hf⟩ := local_volume h (univ_mem (f := 𝓝 p))
    exact ⟨W,hw,hf⟩
  exact ⟨isCompact_univ.measure_lt_top⟩

theorem total_pos : 0 < area h univ :=
  isOpen_univ.measure_pos _ ⟨(Cover.exists_fixed h).choose,mem_univ _⟩

def probability := (area h univ)⁻¹ • area h

instance full_probability : (probability h).IsOpenPosMeasure :=
  (area h).isOpenPosMeasure_smul (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

instance normalized : IsProbabilityMeasure (probability h) where
  measure_univ := ENNReal.inv_mul_cancel (total_pos h).ne' (measure_ne_top _ _)

end K3HermanRings.Volume
end
