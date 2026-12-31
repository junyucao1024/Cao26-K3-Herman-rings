module

public import K3HermanRings.Intersection.Sheet
import Mathlib.Tactic

/-!
# Degree two, with zero area on the overlap

A Borel embedding orders the two points in every geometric fiber. Both
closed inequalities give a measurable bijective sheet. At a fixed point
the determinant of the involution is −1 by the residue formula, so the
projection has vanishing Jacobian there.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Intersection

open Set Projective Geometry Filter Penteract MeasureTheory Calculus Volume Residue Pencil Deck
open scoped Real Topology

variable {s : Param} (h : Good s)

theorem fixed_zero {p : Surface s} (hp : A h p = p) : twice h p = 0 := by
  obtain ⟨U,j,x,hx,hj,rfl⟩ := atlas h p
  have ha := hj.analytic _ hx
  obtain ⟨r,hr,he,ht⟩ := hj.transition hx (ha.post (A_regular h)) hp
  have he' : A h ∘ j =ᶠ[𝓝 x] j ∘ r := ht.mono fun _ hw => hw.2.symm
  have hw := pullback h ha (ha.post (A_regular h)) hr he he'
  rw [A_sign h hj hx] at hw
  have hd : (fderiv ℂ r x).det = -1 := by
    apply mul_left_cancel₀ (nonvanishing h hj hx)
    rw [mul_neg_one,hw]
  let i := (right s 0).index j x
  let l := (right s 1).index j x
  let f := (right s 0).localFun j i
  let g := (right s 1).localFun j l
  let L := packed f g
  have hf : AnalyticAt ℂ f x := (right s 0).hol ha (digit_ne _)
  have hg : AnalyticAt ℂ g x := (right s 1).hol ha (digit_ne _)
  have hl : DifferentiableAt ℂ L (r x) := he.symm ▸ (packed_deriv hf hg).differentiableAt
  have hL : L =ᶠ[𝓝 x] L ∘ r := by
    filter_upwards [ht] with v hv
    change baseAxes s i l (A h (j v)) = baseAxes s i l (j (r v))
    rw [hv.2]
    rfl
  have heq := congrArg ContinuousLinearMap.det (hL.fderiv_eq (𝕜 := ℂ))
  rw [fderiv_comp _ hl hr.differentiableAt,det_comp,hd,he,mul_neg_one] at heq
  have hjac : Calculus.jac f g x = 0 := by rw [← jac_det hf hg]; exact neg_eq_self.mp heq.symm
  change mixed h (right s 0) (right s 1) (j x) = _
  rw [mixed_chart h _ _ hj hx]
  change cross f g x / _ = _
  simp [cross,hjac]

def lower (h : Good s) (b : Surface s → ℝ) := {p | b p ≤ b (A h p)}

theorem lower_measurable {b : Surface s → ℝ} (hb : Measurable b) :
    MeasurableSet (lower h b) :=
  measurableSet_le hb (hb.comp (A h).continuous.measurable)

theorem lower_injective {b : Surface s → ℝ} (hb : Function.Injective b) :
    InjOn (Y s) (lower h b) := by
  intro p hp q hq he
  by_contra hn
  have he' := A_flips h he hn
  have he'' := A_flips h he.symm (Ne.symm hn)
  exact hn (hb (le_antisymm (he' ▸ hp : b p ≤ b q) (he'' ▸ hq : b q ≤ b p)))

theorem lower_surjective (b : Surface s → ℝ) : SurjOn (Y s) (lower h b) univ := by
  intro q _
  obtain ⟨p,rfl⟩ := Cover.projection_surjective s q
  rcases le_total (b p) (b (A h p)) with hp|hp
  · exact ⟨p,hp,rfl⟩
  · exact ⟨A h p,show b (A h p) ≤ b (A h (A h p)) by rwa [A_A],A_fixes h p⟩

theorem double_area : mass h (right s 0) (right s 1) = 2 * π^2 := by
  obtain ⟨b,hb⟩ := exists_measurableEmbedding_real (Surface s)
  let a := fun p => -b p
  have hn : Function.Injective a := fun _ _ he => hb.injective (neg_injective he)
  have he₀ := lower_measurable h hb.measurable
  have he₁ := lower_measurable (b := a) h hb.measurable.neg
  have h₀ := sheet h he₀ (lower_injective h hb.injective) (lower_surjective h b)
  have h₁ := sheet h he₁ (lower_injective h hn) (lower_surjective h a)
  have ho : lower h a \ lower h b = (lower h b)ᶜ := by
    ext p
    change (-b p ≤ -b (A h p) ∧ ¬ b p ≤ b (A h p)) ↔ ¬ b p ≤ b (A h p)
    simp [and_iff_right_iff_imp]
    exact fun h => h.le
  have hi : ∫ p in lower h a, twice h p ∂area h =
      ∫ p in (lower h b)ᶜ, twice h p ∂area h := by
    rw [← ho]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero he₁ sdiff_subset
    rintro p ⟨hp,hp'⟩
    have ht : p ∈ lower h b := by_contra fun hn' => hp' ⟨hp,hn'⟩
    exact fixed_zero h (hb.injective (le_antisymm (neg_le_neg_iff.mp hp) ht))
  rw [hi] at h₁
  have hsum := integral_add_compl he₀ (show Integrable (twice h) (area h) from mixed_integrable h _ _)
  rw [h₀,h₁,← two_mul] at hsum
  exact hsum.symm

end K3HermanRings.Intersection
end
