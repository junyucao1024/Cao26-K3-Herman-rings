module

public import K3HermanRings.Intersection.Action
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import TauCeti.MeasureTheory.Integral.PolarCoord
import Mathlib.Tactic

/-! # Normalization of the Fubini–Study area -/

@[expose] public noncomputable section

namespace K3HermanRings.Intersection

open MeasureTheory Set Filter TauCeti Calculus
open scoped Topology Real

def productDensity (z : CPhase) := density (z 0) * density (z 1)

theorem line_area : ∫ z, density z = π := by
  let f (x : ℝ) := ((1 + x^2)^2)⁻¹
  let g (x : ℝ) := -((1 + x^2)⁻¹) / 2
  have hd (x : ℝ) (_ : x ∈ Ici (0 : ℝ)) : HasDerivAt g (x • f x) x := by
    have hn : 1 + x^2 ≠ 0 := by positivity
    have he := (((((hasDerivAt_id' x).pow 2).const_add 1).inv hn).neg).div_const 2
    convert he using 1
    simp only [f,smul_eq_mul,Nat.cast_ofNat,Pi.pow_apply]
    ring
  have hl : Tendsto g atTop (𝓝 0) := by
    have h₀ : Tendsto (fun x : ℝ => 1 + x^2) atTop atTop :=
      tendsto_atTop_mono (fun x => le_add_of_nonneg_left zero_le_one)
        (tendsto_pow_atTop (by decide : 2 ≠ 0))
    simpa [g] using ((tendsto_inv_atTop_zero.comp h₀).neg.div_const 2)
  change ∫ z : ℂ, f ‖z‖ = _
  rw [integral_fun_norm_complex,integral_Ioi_of_hasDerivAt_of_nonneg' hd _ hl]
  · norm_num [g]
    ring
  · intro x hx
    exact mul_nonneg (le_of_lt hx) (show 0 ≤ f x by unfold f; positivity)

theorem plane_area : ∫ z, productDensity z = π^2 := by
  have he := (volume_preserving_finTwoArrow ℂ).integral_comp'
    (fun z : ℂ × ℂ => density z.1 * density z.2)
  change (∫ z, productDensity z) = ∫ z : ℂ × ℂ, density z.1 * density z.2 ∂volume.prod volume at he
  rw [he,integral_prod_mul,line_area,sq]

theorem plane_integrable : Integrable productDensity volume := by
  by_contra hn
  exact (show (π : ℝ)^2 ≠ 0 by positivity) (plane_area.symm.trans (integral_undef hn))

end K3HermanRings.Intersection
end
