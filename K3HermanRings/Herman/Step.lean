module

public import K3HermanRings.Herman.Approximation
import Mathlib.Tactic

/-! # A complete Newton step on the prescribed strip schedule -/

@[expose] public noncomputable section

namespace K3HermanRings.Herman

variable {ρ γ δ : ℝ} {a : Phase} {p u v : Field2} {t b : CPhase}

private theorem next_error (H : Input ρ γ a p) (U : Approx ρ γ a p δ u t)
    (hv : Bound (width ρ δ - 2 * δ) v (amplitude γ δ))
    (hl : LinearEq (width ρ δ - 2 * δ) a u (error a p u t) v b) :
    Bound (width ρ (δ / 2)) (error a p (u + change u v) (t + b)) (budget γ (δ / 2)) := by
  have hd := U.pos
  have h1 : δ ≤ 1 := by linarith [U.size,H.unit]
  have hE := error_regular a t H.regular U.regular U.maps
  have hD := hE.cauchy U.err hd (show width ρ (δ/2) + δ ≤ width ρ δ by
    rw [width_half]; linarith)
  intro z hz
  have hs := strip_mono (show width ρ (δ/2) ≤ width ρ δ - 2 * δ by
    rw [width_half]; linarith) hz
  have hr := strip_mono (show width ρ δ - 2 * δ ≤ width ρ δ by linarith) hs
  have hch : ‖change u v z‖ ≤ 2 * amplitude γ δ :=
    bound_apply ((frame_bound U.derivative).mono (by linarith)) hv z hs
  have hsmall := hch.trans (increments_le H.gamma hd h1).1
  rw [error_change H.regular U.regular U.maps hl hr hs]
  refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans (next_budget H.gamma hd h1))
  · exact ((fderiv ℂ (error a p u t) z).le_opNorm _).trans
      (mul_le_mul (hD z hz) (hv z hs) (norm_nonneg _) ((norm_nonneg _).trans (hD z hz)))
  · refine (U.taylor H hr hsmall).trans ?_
    gcongr

/-- Uniform control on the final strip, shared by every stage. -/
structure Near (ρ δ : ℝ) (u : Field2) (t : CPhase) (u' : Field2) (t' : CPhase) : Prop where
  val : Bound (ρ/2) (u' - u) δ
  der : Bound (ρ/2) (fderiv ℂ u' - fderiv ℂ u) δ
  ctr : ‖t' - t‖ ≤ δ

theorem Approx.next (U : Approx ρ γ a p δ u t) (H : Input ρ γ a p) :
    ∃ u' t', Approx ρ γ a p (δ/2) u' t' ∧ Near ρ δ u t u' t' := by
  have hd := U.pos
  have hg := H.gamma
  have h1 : δ ≤ 1 := by linarith [U.size,H.unit]
  have hs : width ρ δ - 2 * δ ≤ width ρ δ := by linarith
  have hs' : width ρ (δ/2) ≤ width ρ δ - 2 * δ := by rw [width_half]; linarith
  have h₀ : ρ / 2 ≤ width ρ (δ/2) := by unfold width; linarith
  have hE := error_regular a t H.regular U.regular U.maps
  have hR := error_real a U.real_t H.real U.real U.maps
  obtain ⟨b,hb,hb',v,hv,hv',hvB,hl⟩ := solve_linear H.dc hg hd h1
    (by linarith [width_gt H.pos hd]) U.regular U.real U.derivative hE hR U.err
  have hc := change_regular (U.regular.mono hs) hv
  have hc' := change_real (U.regular.mono hs) (U.real.mono hs) hv'
  have hbC : Bound (width ρ δ - 2 * δ) (change u v) (2 * amplitude γ δ) :=
    bound_apply ((frame_bound U.derivative).mono hs) hvB
  obtain ⟨hdc,hdd⟩ := increments_le hg hd h1
  have hD : Bound (width ρ (δ/2)) (fderiv ℂ (change u v)) (δ/2) :=
    (hc.cauchy hbC hd (by rw [width_half]; linarith)).weaken hdd
  have hsum : ∀ z ∈ Strip (width ρ (δ/2)),
      fderiv ℂ (u + change u v) z = fderiv ℂ u z + fderiv ℂ (change u v) z := by
    intro z hz
    exact ((U.regular.atPoint (strip_mono (hs'.trans hs) hz)).hasFDerivAt.add
      (hc.atPoint (strip_mono hs' hz)).hasFDerivAt).fderiv
  refine ⟨u + change u v, t + b, ?_, ?_⟩
  · refine ⟨by positivity, by linarith [U.size],
      (U.regular.mono (hs'.trans hs)).add (hc.mono hs'),
      (U.real.mono (hs'.trans hs)).add (hc'.mono hs'), by rw [star_add,U.real_t,hb],
      ?_, ?_, next_error H U hvB hl⟩
    · exact ((U.small.mono (hs'.trans hs)).add (hbC.mono hs')).weaken (by linarith)
    · intro z hz
      rw [hsum z hz]
      exact (norm_add_le _ _).trans ((add_le_add (U.deriv z (strip_mono (hs'.trans hs) hz))
        (hD z hz)).trans (by linarith))
  · constructor
    · rw [add_sub_cancel_left]
      exact (hbC.mono (h₀.trans hs')).weaken (by linarith)
    · intro z hz
      rw [Pi.sub_apply, hsum z (strip_mono h₀ hz), add_sub_cancel_left]
      exact (hD z (strip_mono h₀ hz)).trans (by linarith)
    · rw [add_sub_cancel_left]
      exact hb'.trans (budget_le hg hd h1)

end K3HermanRings.Herman
end
