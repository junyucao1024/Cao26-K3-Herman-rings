module

public import K3HermanRings.Intersection.Area
import Mathlib.Tactic

/-! # Change of variables for two pencils on an injective set -/

@[expose] public noncomputable section

namespace K3HermanRings.Intersection

open Set Projective Geometry Filter Metric Penteract MeasureTheory Calculus Volume Residue

variable {s : Param} (h : Good s)

def packed {X : Type*} (f g : X → ℂ) (x : X) : CPhase := ![f x,g x]

theorem packed_deriv {f g : Scalar} {z : CPhase}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    HasFDerivAt (packed f g) (ContinuousLinearMap.pi ![fderiv ℂ f z,fderiv ℂ g z]) z := by
  apply hasFDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hf.differentiableAt.hasFDerivAt
  · exact hg.differentiableAt.hasFDerivAt

theorem jac_det {f g : Scalar} {z : CPhase}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    (fderiv ℂ (packed f g) z).det = jac f g z := by
  rw [(packed_deriv hf hg).fderiv,det_two,jac_eq]
  change d f 0 z * d g 1 z - d g 0 z * d f 1 z = _
  ring

theorem integral_cross {S : Set CPhase} (hm : MeasurableSet S)
    {f g : Scalar} (hf : AnalyticOnNhd ℂ f S) (hg : AnalyticOnNhd ℂ g S)
    (hi : InjOn (packed f g) S) :
    ∫ z in S, cross f g z = ∫ w in packed f g '' S, productDensity w := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hm
    (fun z hz => (((packed_deriv (hf z hz) (hg z hz)).differentiableAt.hasFDerivAt).restrictScalars
      ℝ).hasFDerivWithinAt) hi]
  apply setIntegral_congr_fun hm
  intro z hz
  dsimp only
  rw [real_det,jac_det (hf z hz) (hg z hz),abs_of_nonneg (sq_nonneg _),smul_eq_mul,mul_comm]
  rfl

include h in
theorem local_to_global {P : Set (Surface s) → Prop} (hempty : P ∅)
    (hu : ∀ ⦃S T⦄, MeasurableSet S → MeasurableSet T → Disjoint S T → P S → P T → P (S ∪ T))
    (hc : ∀ ⦃U j⦄, Chart U j → ∀ ⦃S⦄, MeasurableSet S → S ⊆ U → P (j '' S)) :
    ∀ E, MeasurableSet E → P E := by
  let Q (D : Set (Surface s)) := ∃ O, D ⊆ O ∧ IsOpen O ∧
    ∀ ⦃E⦄, MeasurableSet E → E ⊆ O → P E
  have hq : Q univ := by
    refine isCompact_univ.induction_on (p := Q) ?_ ?_ ?_ ?_
    · exact ⟨∅,Subset.rfl,isOpen_empty,fun _ _ he => (subset_empty_iff.mp he).symm ▸ hempty⟩
    · rintro _ _ hd ⟨O,ho,hO,h⟩
      exact ⟨_,hd.trans ho,hO,h⟩
    · rintro _ _ ⟨O,ho,hO,h₁⟩ ⟨D,hd,hD,h₂⟩
      refine ⟨_,union_subset_union ho hd,hO.union hD,?_⟩
      intro E hm he
      have hh : E \ O ⊆ D := fun _ hx => (he hx.1).resolve_left hx.2
      have him := hm.inter hO.measurableSet
      have hdm := hm.diff hO.measurableSet
      have he' : E ∩ O ∪ E \ O = E := by ext; simp
      exact he' ▸ hu him hdm (by exact disjoint_left.mpr fun _ h h' => h'.2 h.2)
        (h₁ him inter_subset_right) (h₂ hdm hh)
    · intro p _
      obtain ⟨U,j,x,hx,hj,rfl⟩ := atlas h p
      refine ⟨_,mem_nhdsWithin_of_mem_nhds (hj.open_image.mem_nhds (mem_image_of_mem _ hx)),
        _,Subset.rfl,hj.open_image,?_⟩
      intro E hm he
      have hh := hc hj (hj.meas_source hm) inter_subset_right
      rwa [image_preimage_inter,inter_eq_self_of_subset_left he] at hh
  obtain ⟨O,ho,_,hh⟩ := hq
  exact fun E hm => hh hm ((subset_univ E).trans ho)

namespace Pencil

variable (P Q : Pencil s) (i l : Digit)

def axes (P Q : Pencil s) (i l : Digit) := packed (affine i ∘ P) (affine l ∘ Q)

def visible (P Q : Pencil s) (i l : Digit) :=
  {p | (P p).rep i ≠ 0 ∧ (Q p).rep l ≠ 0}

include h in
theorem open_visible : IsOpen (visible P Q i l) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  exact inter_mem ((P.cont h).continuousAt.preimage_mem_nhds (Projective.nonvanishing hp.1))
    ((Q.cont h).continuousAt.preimage_mem_nhds (Projective.nonvanishing hp.2))

include h in
theorem axes_cont : ContinuousOn (axes P Q i l) (visible P Q i l) := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro b
  fin_cases b
  · exact (affine_cont hp.1).comp (P.cont h).continuousAt
  · exact (affine_cont hp.2).comp (Q.cont h).continuousAt

theorem area_axes {E : Set (Surface s)} (hm : MeasurableSet E)
    (he : E ⊆ visible P Q i l) (hi : InjOn (axes P Q i l) E) :
    ∫ p in E, mixed h P Q p ∂area h = ∫ z in axes P Q i l '' E, productDensity z := by
  let a := axes P Q i l
  let R (S : Set (Surface s)) := S ⊆ visible P Q i l → InjOn a S →
    ∫ p in S, mixed h P Q p ∂area h = ∫ z in a '' S, productDensity z
  refine local_to_global h (P := R) ?_ ?_ ?_ E hm he hi
  · intro _ _
    simp
  · intro S T hs ht hd hS hT e f
    obtain ⟨e₁,e₂⟩ := union_subset_iff.mp e
    have h₁ := f.mono (subset_union_left (s := S) (t := T))
    have h₂ := f.mono (subset_union_right (s := S) (t := T))
    have hn : Disjoint (a '' S) (a '' T) := by
      apply disjoint_left.mpr
      rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he'⟩
      exact disjoint_left.mp hd hp (f (Or.inr hq) (Or.inl hp) he' ▸ hq)
    have ha := ht.image_of_continuousOn_injOn ((axes_cont h P Q i l).mono e₂) h₂
    rw [setIntegral_union hd ht (mixed_integrable h P Q).integrableOn
        (mixed_integrable h P Q).integrableOn,image_union,
      setIntegral_union hn ha plane_integrable.integrableOn plane_integrable.integrableOn,
      hS e₁ h₁,hT e₂ h₂]
  · intro U j hj S hs hsU hv hf
    have he₁ (z) (hz : z ∈ S) := (hv (mem_image_of_mem j hz)).1
    have he₂ (z) (hz : z ∈ S) := (hv (mem_image_of_mem j hz)).2
    rw [integral_chart h P Q hj hs hsU he₁ he₂,image_image]
    exact integral_cross hs (fun z hz => P.hol (hj.analytic _ (hsU hz)) (he₁ z hz))
      (fun z hz => Q.hol (hj.analytic _ (hsU hz)) (he₂ z hz))
      (hf.comp (hj.inj.mono hsU) (mapsTo_image _ _))

end Pencil
end K3HermanRings.Intersection
end
