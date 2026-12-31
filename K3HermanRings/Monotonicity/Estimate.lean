module

public import K3HermanRings.Monotonicity.Inner
import Mathlib.Tactic

/-!
# Local mass of a holomorphic surface

A compact sublevel set through a regular point has mass bounded
below in terms of the radius and the number of target coordinates.
The power of that number is immaterial for exponential growth.
-/

public noncomputable section

namespace K3HermanRings.Monotonicity

open Set Filter Calculus MeasureTheory

variable {ι : Type} [Fintype ι] {f : ι → Scalar} {x : CPhase}
  {U K : Set CPhase} {R : ℝ}

theorem cancel_scale {N t R m : ℝ} (hn : 0 < N) (ht : 0 < t) (hr : 0 < R)
    (he : R^4 / (32 * (9*N*t^2)^2) * (t^4 * unitVolume) ≤ 2 * R^2 * m) :
    R^2 * unitVolume ≤ 5184 * N^2 * m := by
  field_simp at he
  linarith

theorem Patch.mass (p : Patch f U K R) (hx : x ∈ U)
    (hz : ∀ i, f i x = 0) (hj : ∃ i j, jac (f i) (f j) x ≠ 0) :
    R^2 * unitVolume ≤ 5184 * (Fintype.card ι : ℝ)^2 * ∫ y in K, weight f y := by
  obtain ⟨i,j,hm⟩ := maximal hj
  obtain ⟨t,S,ht,hR,hc,hs,hl,he⟩ := p.inner hx hz hm
  have hn : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  let b := scale ι t
  have hb : 0 < b := by unfold b scale; positivity
  have hJ : IntegrableOn (fun y => ‖jac (f i) (f j) y‖^2) S :=
    ContinuousOn.integrableOn_compact hc fun y hy =>
      (((p.analytic y (hs hy) i).fderiv.continuousAt.clm_apply
        (cd_ham (n := 1) (p.analytic y (hs hy) j)).continuousAt).norm.pow 2).continuousWithinAt
  have hk : IntegrableOn (fun y => kernel R b (radius f y) * weight f y) K :=
    ContinuousOn.integrableOn_compact p.compact fun y hy =>
      ((p.regular hb hy).2.mul (cont_weight (p.analytic y hy))).continuousWithinAt
  apply cancel_scale hn ht p.pos
  apply le_trans _ (p.weighted hb)
  apply le_trans _ (setIntegral_mono_set hk
    (Eventually.of_forall fun y => mul_nonneg (kernel_nn _ hb (radius_nn f y)) (weight_nn f y))
    (Eventually.of_forall hs))
  rw [← he,← integral_const_mul]
  refine setIntegral_mono_on (hJ.const_mul _) (hk.mono_set hs) hc.measurableSet fun y hy => ?_
  exact mul_le_mul (kernel_bound hb (radius_nn _ _) (hl y hy) hR) (weight_le _ _ _ _)
    (sq_nonneg _) (kernel_nn _ hb (radius_nn _ _))

end K3HermanRings.Monotonicity
end
