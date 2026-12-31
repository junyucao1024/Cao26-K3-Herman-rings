module

public import K3HermanRings.Residue.Mobius
import Mathlib.Tactic

/-! # Transition laws on overlaps of ambient frames -/

@[expose] public noncomputable section

namespace K3HermanRings.Geometry.Frame

open Residue Projective Filter
open scoped Topology

variable (F G : Frame)

structure Overlap (z : Four) : Prop where
  one : F.one.crosses G.one z.1
  two : F.two.crosses G.two z.2

def transition := Prod.map (F.one.transition G.one) (F.two.transition G.two)

def scale (z : Four) := F.one.product G.one z.1 * F.two.product G.two z.2

theorem transition_read (z : Four) : F.transition G z = G.read (F.param z) :=
  Prod.ext (G.one.read_proj (F.one.valid _)).symm (G.two.read_proj (F.two.valid _)).symm

variable {F G} {z : Four} {s : Param}

theorem overlap_iff : F.Overlap G z ↔ G.sees (F.param z) :=
  ⟨fun h => ⟨(PairFrame.crosses_iff _ _ _).mp h.one,(PairFrame.crosses_iff _ _ _).mp h.two⟩,
    fun h => ⟨(PairFrame.crosses_iff _ _ _).mpr h.1,(PairFrame.crosses_iff _ _ _).mpr h.2⟩⟩

theorem read_change {p : Surface s} (hp : F.sees p.val) :
    F.transition G (F.readOn p) = G.readOn p := by
  rw [transition_read,readOn,F.param_read hp,readOn]

theorem read_overlap {p : Surface s} (hp : F.sees p.val) (hq : G.sees p.val) :
    F.Overlap G (F.readOn p) := overlap_iff.mpr (by rwa [readOn,F.param_read hp])

namespace Overlap

variable (h : F.Overlap G z)
include h

theorem event : ∀ᶠ y in 𝓝 z, F.Overlap G y := by
  filter_upwards [continuousAt_fst.tendsto.eventually h.one.event,
    continuousAt_snd.tendsto.eventually h.two.event] with y ha hb
  exact ⟨ha,hb⟩

theorem diff : DifferentiableAt ℂ (F.transition G) z :=
  (HasFDerivAt.prodMap z h.one.diff.hasFDerivAt h.two.diff.hasFDerivAt).differentiableAt

theorem scale_diff : DifferentiableAt ℂ (F.scale G) z :=
  (h.one.product_diff.comp z differentiableAt_fst).mul (h.two.product_diff.comp z differentiableAt_snd)

theorem scale_ne : F.scale G z ≠ 0 := mul_ne_zero h.one.nonzero h.two.nonzero

theorem weight :
    G.wt * (fderiv ℂ (F.transition G) z).det = F.scale G z ^ 2 * F.wt := by
  have hd := HasFDerivAt.prodMap z h.one.diff.hasFDerivAt h.two.diff.hasFDerivAt
  rw [transition,hd.fderiv]
  have he (A B : EndV) : (A.prodMap B).det = A.det * B.det :=
    LinearMap.det_prodMap A.toLinearMap B.toLinearMap
  rw [he,wt,wt,scale,mul_pow,mul_mul_mul_comm G.one.wt,h.one.weight,h.two.weight]
  ring

theorem det_ne : (fderiv ℂ (F.transition G) z).det ≠ 0 :=
  right_ne_zero_of_mul (h.weight.symm ▸ mul_ne_zero (pow_ne_zero 2 h.scale_ne) F.wt_ne)

theorem scale_section (s : Param) :
    G.sectionAt s (F.transition G z) = F.scale G z • F.sectionAt s z := by
  change eqns s (G.one.lift (F.one.transition G.one z.1))
    (G.two.lift (F.two.transition G.two z.2)) = _
  rw [h.one.lift,h.two.lift,eqns_scale]
  unfold scale PairFrame.product sectionAt
  rw [mul_mul_mul_comm]
  congr 1
  ring

theorem normal (he : F.sectionAt s z = 0) :
    (G.J s (F.transition G z)).comp (fderiv ℂ (F.transition G) z) =
      F.scale G z • F.J s z := by
  have hh : G.sectionAt s ∘ F.transition G =ᶠ[𝓝 z]
      (fun y => F.scale G y • F.sectionAt s y) :=
    h.event.mono fun _ hy => hy.scale_section s
  have hd := h.scale_diff.hasFDerivAt.fun_smul (F.section_diff s z).hasFDerivAt
  rw [he] at hd
  have ht := ((G.section_diff s _).hasFDerivAt.comp z h.diff.hasFDerivAt).unique
    (hh.hasFDerivAt_iff.mpr hd)
  rw [J,J,ht]
  apply ContinuousLinearMap.ext
  intro v
  simp

end Overlap

end K3HermanRings.Geometry.Frame
end
