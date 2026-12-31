module

public import K3HermanRings.Strip.Basic
import Mathlib.Tactic

/-! # Complex conjugation on the strip -/

@[expose] public noncomputable section

namespace K3HermanRings

open KAM Filter
open scoped Topology

variable {r A : ℝ} {z w : CPhase} {f g : Field2}

def RealOnStrip (r : ℝ) (f : Field2) : Prop := ∀ z ∈ Strip r, f (star z) = star (f z)

theorem RealOnStrip.mono (hf : RealOnStrip r f) {s : ℝ} (h : s ≤ r) : RealOnStrip s f :=
  fun z hz => hf z (strip_mono h hz)

theorem RealOnStrip.add (hf : RealOnStrip r f) (hg : RealOnStrip r g) :
    RealOnStrip r (f + g) := fun z hz => by
  simp only [Pi.add_apply, hf z hz, hg z hz, star_add]

theorem RealOnStrip.real (hf : RealOnStrip r f) (hr : 0 < r) (x : Phase) :
    star (f (cpx x)) = f (cpx x) := by
  rw [← hf _ (cpx_mem hr x), star_cpx]

theorem RealOnStrip.deriv (hf : RealOnStrip r f) (hd : DifferentiableOn ℂ f (Strip r))
    (hz : z ∈ Strip r) (w : CPhase) :
    fderiv ℂ f (star z) (star w) = star (fderiv ℂ f z w) := by
  have he : f =ᶠ[𝓝 (star z)] (star ∘ f ∘ star) := by
    filter_upwards [(strip_open r).mem_nhds (strip_star hz)] with y hy
    simp only [Function.comp_apply, hf y hy, star_star]
  have hh := (hd.differentiableAt ((strip_open _).mem_nhds hz)).hasFDerivAt.star_star
  rw [(hh.congr_of_eventuallyEq he).fderiv]
  change star (fderiv ℂ f z (star (star w))) = _
  rw [star_star]

theorem reflected_holomorphic (hf : DifferentiableOn ℂ f (Strip r)) :
    DifferentiableOn ℂ (star ∘ f ∘ star) (Strip r) := by
  intro z hz
  have h := (hf.differentiableAt ((strip_open r).mem_nhds (strip_star hz))).star_star
  rw [star_star] at h
  exact h.differentiableWithinAt

theorem realOnStrip_of_real (hr : 0 < r) (hf : DifferentiableOn ℂ f (Strip r))
    (hreal : ∀ x : Phase, star (f (cpx x)) = f (cpx x)) : RealOnStrip r f := by
  have h0 : ∀ x : Phase, (f - (star ∘ f ∘ star)) (cpx x) = 0 := by
    intro x
    simp only [Pi.sub_apply, Function.comp_apply, star_cpx, hreal, sub_self]
  intro z hz
  have hh := strip_identity hr (hf.sub (reflected_holomorphic hf)) h0 _ (strip_star hz)
  simpa only [Pi.sub_apply, Function.comp_apply, star_star, sub_eq_zero] using hh

def symmPart (f : Field2) (z : CPhase) := (2 : ℂ)⁻¹ • (f z + star (f (star z)))

theorem symmPart_real (r : ℝ) (f : Field2) : RealOnStrip r (symmPart f) := by
  intro z _
  simp [symmPart, star_smul, add_comm]

theorem Regular.symmPart (hf : Regular r f) : Regular r (K3HermanRings.symmPart f) := by
  refine ⟨(differentiableOn_const ((2 : ℂ)⁻¹)).smul (hf.hol.add (reflected_holomorphic hf.hol)), ?_⟩
  intro i z hz
  have hh : star (Pi.single i 1 : CPhase) = Pi.single i 1 := by
    ext j
    simp [Pi.single_apply]
  simp only [K3HermanRings.symmPart, hf.per i z hz, star_add, hh, hf.per i _ (strip_star hz)]

theorem norm_half_sum (hz : ‖z‖ ≤ A) (hw : ‖w‖ ≤ A) :
    ‖(2 : ℂ)⁻¹ • (z + star w)‖ ≤ A := by
  rw [norm_smul, norm_inv, Complex.norm_ofNat, inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_star]
  linarith

theorem Bound.symmPart (h : Bound r f A) : Bound r (K3HermanRings.symmPart f) A :=
  fun z hz => norm_half_sum (h z hz) (h _ (strip_star hz))

end K3HermanRings
end
