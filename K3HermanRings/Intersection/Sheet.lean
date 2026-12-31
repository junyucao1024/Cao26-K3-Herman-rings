module

public import K3HermanRings.Intersection.Image
import Mathlib.Tactic

/-!
# Area of one measurable sheet

We work on the affine plane in the target. The complement is covered
by three charts and has zero pullback area on each injective sheet.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Intersection

open Set Projective Geometry Filter Metric Penteract MeasureTheory Calculus Volume Residue Pencil
open scoped Real Topology

variable {s : Param} (h : Good s)

theorem affine_inj {p q : PLine} {i : Digit} (hp : p.rep i ≠ 0) (hq : q.rep i ≠ 0)
    (he : affine i p = affine i q) : p = q := by
  have he' := (div_eq_div_iff hp hq).mp he
  rw [← point_rep p,← point_rep q,point_eq p.rep_ne_zero q.rep_ne_zero,det]
  fin_cases i
  · change p.rep 1 * q.rep 0 = q.rep 1 * p.rep 0 at he'
    linear_combination -he'
  · change p.rep 0 * q.rep 1 = q.rep 0 * p.rep 1 at he'
    linear_combination he'

abbrev Y (s : Param) (p : Surface s) := p.val.2
abbrev baseAxes (s : Param) := axes (right s 0) (right s 1)
abbrev validAxes (s : Param) := visible (right s 0) (right s 1)
abbrev twice (h : Good s) := mixed h (right s 0) (right s 1)

variable {E : Set (Surface s)} {i l : Digit}

theorem axes_inj (he : E ⊆ validAxes s i l) (hi : InjOn (Y s) E) :
    InjOn (baseAxes s i l) E := by
  intro p hp q hq hh
  apply hi hp hq
  exact funext (Fin.forall_fin_two.mpr
    ⟨affine_inj (he hp).1 (he hq).1 (congrFun hh 0),
     affine_inj (he hp).2 (he hq).2 (congrFun hh 1)⟩)

theorem axes_area (hm : MeasurableSet E) (he : E ⊆ validAxes s i l) (hi : InjOn (Y s) E) :
    ∫ p in E, twice h p ∂area h = ∫ z in baseAxes s i l '' E, productDensity z :=
  area_axes h _ _ i l hm he (axes_inj he hi)

theorem zero_infinity (hm : MeasurableSet E) (he : E ⊆ validAxes s i l)
    (hi : InjOn (Y s) E) (hn : ∀ p ∈ E, p ∉ validAxes s 0 0) :
    ∫ p in E, twice h p ∂area h = 0 := by
  rw [axes_area h hm he hi]
  have hh : baseAxes s i l '' E ⊆ {z : CPhase | z 0 = 0} ∪ {z | z 1 = 0} := by
    rintro _ ⟨p,hp,rfl⟩
    by_cases ht : (Y s p 0).rep 0 = 0
    · left
      change affine i (Y s p 0) = 0
      fin_cases i <;> simp [affine,ht]
    · have hd : (Y s p 1).rep 0 = 0 := by_contra fun hv => hn p hp ⟨ht,hv⟩
      right
      change affine l (Y s p 1) = 0
      fin_cases l <;> simp [affine,hd]
  have hzero (b : Digit) : volume {z : CPhase | z b = 0} = 0 :=
    Measure.pi_hyperplane (fun _ => volume) b 0
  exact setIntegral_measure_zero _ (measure_mono_null hh (measure_union_null (hzero 0) (hzero 1)))

theorem omit_infinity (hm : MeasurableSet E) (hi : InjOn (Y s) E)
    (hn : ∀ p ∈ E, p ∉ validAxes s 0 0) :
    ∫ p in E, twice h p ∂area h = 0 := by
  let B := validAxes s 0 1
  let C := validAxes s 1 0
  have hb : MeasurableSet B := (open_visible h _ _ _ _).measurableSet
  have hc : MeasurableSet C := (open_visible h _ _ _ _).measurableSet
  have ha (S : Set (Surface s)) (hs : S ⊆ E) (hs' : MeasurableSet S) {i l}
      (ht : S ⊆ validAxes s i l) : ∫ p in E \ S, twice h p ∂area h =
      ∫ p in E, twice h p ∂area h := by
    rw [setIntegral_sdiff hs' (mixed_integrable h _ _).integrableOn hs,
      zero_infinity h hs' ht (hi.mono hs) (fun p hp => hn p (hs hp)),sub_zero]
  have hd : E \ (B ∪ C) ⊆ validAxes s 1 1 := by
    rintro p ⟨hp,hp'⟩
    rcases binary_ne (Y s p 0).rep_ne_zero with hl|hl <;>
      rcases binary_ne (Y s p 1).rep_ne_zero with hr|hr
    · exact (hn p hp ⟨hl,hr⟩).elim
    · exact (hp' (Or.inl ⟨hl,hr⟩)).elim
    · exact (hp' (Or.inr ⟨hl,hr⟩)).elim
    · exact ⟨hl,hr⟩
  rw [← ha _ inter_subset_left (hm.inter hb) (i := 0) (l := 1) inter_subset_right]
  have he : E \ (E ∩ B) = E \ B := by ext; simp
  rw [he]
  have hi' : Integrable (twice h) (area h) := mixed_integrable h _ _
  have he' : (E \ B) \ ((E \ B) ∩ C) = E \ (B ∪ C) := by ext; simp; tauto
  have hg : (E \ B) ∩ C ⊆ E := inter_subset_left.trans sdiff_subset
  have h0 := zero_infinity h ((hm.diff hb).inter hc)
    (show (E \ B) ∩ C ⊆ validAxes s 1 0 from inter_subset_right) (hi.mono hg)
    (fun p hp => hn p (hg hp))
  have hh := setIntegral_sdiff ((hm.diff hb).inter hc) hi'.integrableOn inter_subset_left
  rw [he',h0,sub_zero,zero_infinity h (hm.diff (hb.union hc)) hd (hi.mono sdiff_subset)
    (fun p hp => hn p hp.1)] at hh
  exact hh.symm

theorem sheet (hm : MeasurableSet E) (hi : InjOn (Y s) E) (hs : SurjOn (Y s) E univ) :
    ∫ p in E, twice h p ∂area h = π^2 := by
  have hvis := (open_visible h (right s 0) (right s 1) 0 0).measurableSet
  have ha : baseAxes s 0 0 '' (E ∩ validAxes s 0 0) = univ := by
    apply eq_univ_of_forall
    intro z
    let v (i : Digit) : Vec := ![1,z i]
    have hv : Valid v := fun _ => rep_ne (i := 0) one_ne_zero
    obtain ⟨p,hp,he⟩ := hs (mem_univ (proj v))
    have he' (i) : point (v i) = Y s p i := congrFun he.symm i
    have hn (i) : (Y s p i).rep 0 ≠ 0 := (digit_iff (hv i) (he' i)).mpr one_ne_zero
    refine ⟨p,⟨hp,hn 0,hn 1⟩,?_⟩
    have ha' (i) : affine 0 (Y s p i) = z i := by rw [affine_eq (hv i) (he' i)]; simp [v]
    exact funext (Fin.forall_fin_two.mpr ⟨ha' 0,ha' 1⟩)
  have ht := axes_area h (hm.inter hvis) inter_subset_right (hi.mono inter_subset_left)
  rw [ha,setIntegral_univ,plane_area] at ht
  have hc := setIntegral_sdiff (hm.inter hvis)
    (show IntegrableOn (twice h) E (area h) from (mixed_integrable h _ _).integrableOn)
    inter_subset_left
  rw [ht,omit_infinity h (hm.diff (hm.inter hvis)) (hi.mono sdiff_subset)
    (fun _ hp he => hp.2 ⟨hp.1,he⟩)] at hc
  exact sub_eq_zero.mp hc.symm

end K3HermanRings.Intersection
end
