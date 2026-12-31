module

public import K3HermanRings.Triple.Derivative
import Mathlib.Tactic

/-! # Smoothness of every auxiliary three-factor model -/

@[expose] public noncomputable section

namespace K3HermanRings.Triple

open Projective Model Penteract Cover Geometry Set Filter Metric
open scoped Topology Real

variable {s : Param}

variable (F : Frame)

theorem variation (s : Param) :
    (fun z => det (F.sectionAt s z) (column s F (F.one.m 1) z)) =
      fun z => det (F.one.x 1) (F.one.m 1) * equation s F z := by
  funext z
  refine ((pencil_bilinear s (F.two.lift z.2)).minor (F.one.lift z.1 0)
    (F.one.lift z.1 1) (F.one.m 1)).trans ?_
  have he : det (F.one.lift z.1 1) (F.one.m 1) = det (F.one.x 1) (F.one.m 1) := by
    simp [PairFrame.lift,det_add_left,det_smul_left]
  rw [he]
  rfl

theorem transfer (h : Good s) (he : F.sectionAt s 0 = 0) :
    fderiv ℂ (equation s F) 0 ≠ 0 := by
  have hv : column s F (F.one.m 1) 0 ≠ 0 :=
    (pencil_proper h (F.two.valid 0)).second_nonzero (F.one.valid 0 0)
      (z := F.one.lift 0 1) he (F.one.trans 0 1)
  obtain ⟨v,hv'⟩ := exists_other hv
  obtain ⟨u,hu⟩ := F.full_rank h he v
  have hd := det_at_zero (F.section_diff s) (column_diff s F (F.one.m 1)) he u
  intro hz
  rw [variation,fderiv_const_mul (equation_diff s F 0),hz] at hd
  simp at hd
  apply hv'
  rw [det_swap,← hu]
  exact neg_eq_zero.mpr hd.symm

theorem smooth_three (h : Good s) : SmoothThree s := by
  intro F he
  simp only [equation,Prod.fst_zero,Prod.snd_zero,PairFrame.lift_zero] at he
  obtain ⟨w,hw,hc⟩ := ((pencil_bilinear s F.two.x).quad_kernel _).mp he
  obtain ⟨v,hv⟩ := exists_other hw
  have hm : Transverse ![F.one.x 0,w] ![F.one.m 0,v] := Fin.forall_fin_two.mpr ⟨F.one.good 0,hv⟩
  let G : Frame := ⟨⟨_,_,hm⟩,F.two⟩
  have hg : G.sectionAt s 0 = 0 := by
    simp only [Frame.sectionAt,Prod.fst_zero,Prod.snd_zero,PairFrame.lift_zero]
    exact hc
  have hh : equation s G = equation s F := rfl
  rw [← hh]
  exact transfer G h hg

theorem smooth_models (h : Good s) : SmoothModels s :=
  fun σ => ⟨smooth_three (h.relabel σ),fun F => F.full_rank (h.relabel σ)⟩

end K3HermanRings.Triple
end
