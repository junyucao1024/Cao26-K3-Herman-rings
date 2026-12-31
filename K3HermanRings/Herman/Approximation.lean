module

public import K3HermanRings.Herman.Error
public import K3HermanRings.Herman.Budget
import Mathlib.Tactic

/-! # Admissible approximations to the lifted conjugacy -/

@[expose] public noncomputable section

namespace K3HermanRings.Herman

open Set KAM

structure Input (ρ γ : ℝ) (a : Phase) (p : Field2) : Prop where
  pos : 0 < ρ
  unit : ρ ≤ 1
  gamma : 0 < γ
  dc : DC γ a
  regular : Regular (2 * ρ) p
  real : RealOnStrip (2 * ρ) p
  small : Bound (2 * ρ) p (budget γ (ρ / 16))

/-- Both reserves increase as the strip shrinks. -/
structure Approx (ρ γ : ℝ) (a : Phase) (p : Field2) (δ : ℝ) (u : Field2) (t : CPhase) : Prop where
  pos : 0 < δ
  size : δ ≤ ρ / 16
  regular : Regular (width ρ δ) u
  real : RealOnStrip (width ρ δ) u
  real_t : star t = t
  small : Bound (width ρ δ) u (ρ/4 - δ)
  deriv : Bound (width ρ δ) (fderiv ℂ u) (1/8 - δ)
  err : Bound (width ρ δ) (error a p u t) (budget γ δ)

variable {ρ γ δ : ℝ} {a : Phase} {p u : Field2} {t : CPhase}

theorem Input.initial (H : Input ρ γ a p) : Approx ρ γ a p (ρ / 16) 0 0 := by
  have hr := H.pos
  have hh := H.unit
  constructor
  · positivity
  · exact le_rfl
  · exact regular_const _ 0
  · intro z _
    simp
  · simp
  · intro z _
    rw [Pi.zero_apply, norm_zero]
    linarith
  · intro z _
    change ‖fderiv ℂ (Function.const CPhase (0 : CPhase)) z‖ ≤ _
    rw [fderiv_const, Pi.zero_apply, norm_zero]
    linarith
  · rw [width_start]
    intro z hz
    simpa only [error, Pi.zero_apply, liftMap, add_zero, zero_add, sub_zero] using
      H.small z (strip_mono (by linarith : ρ ≤ 2 * ρ) hz)

theorem Approx.maps (U : Approx ρ γ a p δ u t) :
    MapsTo (liftMap u) (Strip (width ρ δ)) (Strip (2 * ρ)) := by
  intro z hz
  exact strip_add hz (U.small z hz) (by linarith [width_le U.size, U.size, U.pos])

theorem Approx.derivative (U : Approx ρ γ a p δ u t) :
    Bound (width ρ δ) (fderiv ℂ u) (1/8) :=
  U.deriv.weaken (by linarith [U.pos])

theorem Input.unit_bound (H : Input ρ γ a p) : Bound (2 * ρ) p 1 := by
  refine H.small.weaken ?_
  have := budget_le H.gamma (show 0 < ρ / 16 by linarith [H.pos]) (by linarith [H.unit])
  linarith [H.unit]

theorem Input.second (H : Input ρ γ a p) (hd : 0 < δ) (hs : δ ≤ ρ / 16) :
    Bound (3 * ρ / 2) (fderiv ℂ (fderiv ℂ p)) (1 / δ / δ) :=
  (H.regular.deriv.mono (by linarith : 2 * ρ - δ ≤ 2 * ρ)).cauchy (H.regular.cauchy H.unit_bound hd
    (show 2 * ρ - δ + δ ≤ 2 * ρ by linarith)) hd (by linarith)

theorem Approx.taylor (U : Approx ρ γ a p δ u t) (H : Input ρ γ a p)
    {z w : CPhase} (hz : z ∈ Strip (width ρ δ)) (hw : ‖w‖ ≤ δ / 2) :
    ‖p (liftMap u z + w) - p (liftMap u z) - fderiv ℂ p (liftMap u z) w‖ ≤
      1 / δ / δ / 2 * ‖w‖ ^ 2 := by
  have hr := H.pos
  have hd := U.pos
  have h₀ : liftMap u z ∈ Strip (5 * ρ / 4) :=
    strip_add hz (U.small z hz) (by linarith [width_le U.size])
  have h₁ : liftMap u z + w ∈ Strip (3 * ρ / 2) := strip_add h₀ hw (by linarith [U.size])
  apply KAM.taylor (strip_open (3 * ρ / 2))
    (H.regular.mono (by linarith : 3 * ρ / 2 ≤ 2 * ρ)).hol (H.second hd U.size)
  exact (convex_complexStrip _ _).segment_subset
    (strip_mono (by linarith : 5 * ρ / 4 ≤ 3 * ρ / 2) h₀) h₁

end K3HermanRings.Herman
end
