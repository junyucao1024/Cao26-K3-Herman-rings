module

public import K3HermanRings.Geometry.Jacobian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Tactic

/-!
# Completing the equations to an invertible change of variables

The first two new coordinates restrict to local parameters. The last
two are precisely the given equations, without a change of generators.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Geometry

open Filter Projective Module
open scoped Topology

abbrev Row := Four →L[ℂ] Vec

theorem invertible {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {L : E →L[ℂ] E} (h : ∀ v, L v = 0 → v = 0) :
    L.IsInvertible := by
  have hi : Function.Injective L := by
    intro x y he
    exact sub_eq_zero.mp (h (x-y) (by rw [map_sub,he,sub_self]))
  have hb : Function.Bijective L.toLinearMap :=
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨(LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv,rfl⟩

theorem supplement {J : Row} (h : Function.Surjective J) :
    ∃ L : Row, (L.prod J).IsInvertible := by
  let K := LinearMap.ker J.toLinearMap
  have hd : finrank ℂ K = finrank ℂ Vec := by
    have hh := J.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr h,finrank_top,Module.finrank_prod] at hh
    exact Nat.add_left_cancel hh
  let e := LinearEquiv.ofFinrankEq K Vec hd
  obtain ⟨g,hg⟩ := K.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr K.subtype_injective)
  refine ⟨(e.toLinearMap.comp g).toContinuousLinearMap,invertible ?_⟩
  intro v hv
  let w : K := ⟨v,congrArg Prod.snd hv⟩
  have hw : g v = w := DFunLike.congr_fun hg w
  have he : e (g v) = 0 := congrArg Prod.fst hv
  rw [hw] at he
  exact congrArg Subtype.val (e.map_eq_zero_iff.mp he)

theorem right_inverse {J : Row} (h : Function.Surjective J) :
    ∃ R : Vec →L[ℂ] Four, ∀ v, J (R v) = v := by
  obtain ⟨r,hr⟩ := J.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr h)
  exact ⟨r.toContinuousLinearMap,fun v => DFunLike.congr_fun hr v⟩

theorem analytic_inverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : E → E} {x : E} (hf : AnalyticAt ℂ f x) (hi : (fderiv ℂ f x).IsInvertible) :
    ∃ g, AnalyticAt ℂ g (f x) ∧ g (f x) = x ∧
      (∀ᶠ z in 𝓝 x, g (f z) = z) ∧ ∀ᶠ v in 𝓝 (f x), f (g v) = v := by
  obtain ⟨L,hL⟩ := hi
  have hs : HasStrictFDerivAt f (L : E →L[ℂ] E) x := by rw [hL]; exact hf.hasStrictFDerivAt
  exact ⟨hs.localInverse f L x,
    (hs.toOpenPartialHomeomorph f).analyticAt_symm' hs.mem_toOpenPartialHomeomorph_source
      hf hs.hasFDerivAt.fderiv,hs.localInverse_apply_image,hs.eventually_left_inverse,
    hs.eventually_right_inverse⟩

namespace Frame

variable (F : Frame) (s : Param) (L : Row)

def augmented (z : Four) : Four := (L z,F.sectionAt s z)

theorem augmented_analytic (z : Four) : AnalyticAt ℂ (F.augmented s L) z :=
  (L.analyticAt z).prod (F.section_analytic _ _)

theorem derivative (z : Four) :
    fderiv ℂ (F.augmented s L) z = L.prod (F.J s z) :=
  (L.hasFDerivAt.prodMk ((F.section_diff s z).hasFDerivAt)).fderiv

variable {s L} {z : Four}

theorem parameters (he : F.sectionAt s z = 0) (hi : (L.prod (F.J s z)).IsInvertible) :
    ∃ f : Vec → Four, AnalyticAt ℂ f (L z) ∧ f (L z) = z ∧
      (∀ᶠ u in 𝓝 (L z), L (f u) = u ∧ F.sectionAt s (f u) = 0) ∧
      ∀ᶠ y in 𝓝 z, F.sectionAt s y = 0 → f (L y) = y := by
  rw [← F.derivative] at hi
  obtain ⟨g,hg,hg',hl,hr⟩ := analytic_inverse (F.augmented_analytic s L z) hi
  have hh : F.augmented s L z = (L z,0) := Prod.ext rfl he
  rw [hh] at hg hg' hr
  have ha : AnalyticAt ℂ (fun u : Vec => (u,(0:Vec))) (L z) :=
    analyticAt_id.prod analyticAt_const
  refine ⟨fun u => g (u,0),hg.comp (f := fun u : Vec => (u,(0:Vec))) ha,hg',?_,?_⟩
  · filter_upwards [ha.continuousAt.tendsto.eventually hr] with u hu
    exact Prod.ext_iff.mp hu
  · filter_upwards [hl] with y hy
    intro hy'
    rwa [augmented,hy'] at hy

end Frame
end K3HermanRings.Geometry
end
