module

public import K3HermanRings.Numerals
public import K3HermanRings.Calculus.FubiniStudy
import Mathlib.Tactic

/-!
# Pencils on the projective model

A pencil is a holomorphic map to a projective line. The coordinate
pencils and their translates are defined without choosing a chart.
-/

@[expose] public noncomputable section

open scoped K3HermanRings.Numerals

namespace K3HermanRings.Intersection

open Set Filter Projective Calculus TauCeti
open scoped Topology ContDiff

variable {s t : Param} {x : CPhase} {v : Vec} {p : PLine} {i : Digit}

def affine (i : Digit) (p : PLine) : ℂ := p.rep (i+1) / p.rep i

theorem good_digit (p : PLine) : ∃ i, p.rep i ≠ 0 := Function.ne_iff.mp p.rep_ne_zero
def digit (p : PLine) := (good_digit p).choose
theorem digit_ne (p : PLine) : p.rep (digit p) ≠ 0 := (good_digit p).choose_spec

theorem digit_iff (hv : v ≠ 0) (hp : point v = p) : p.rep i ≠ 0 ↔ v i ≠ 0 := by
  obtain ⟨a,ha,he⟩ := represents hv hp
  simp [he,ha]

theorem affine_eq (hv : v ≠ 0) (hp : point v = p) (i : Digit) :
    affine i p = v (i+1) / v i := by
  obtain ⟨a,ha,he⟩ := represents hv hp
  simp [affine,he,mul_div_mul_left _ _ ha]

theorem affine_cont (hi : p.rep i ≠ 0) : ContinuousAt (affine i) p := by
  have he : affine i = fun q => normRep i q (i+1) := by
    ext q
    simp [affine,normRep,div_eq_inv_mul]
  rw [he]
  exact (continuous_apply _).continuousAt.comp (normRep_cont hi)

def size (v : Vec) := ‖v 0‖^2 + ‖v 1‖^2

theorem size_pos (hv : v ≠ 0) : 0 < size v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have h : 0 < ‖v i‖^2 := pow_pos (norm_pos_iff.mpr hi) _
  fin_cases i
  · exact add_pos_of_pos_of_nonneg h (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) h

theorem size_scale (a : ℂ) (v : Vec) : size (a • v) = ‖a‖^2 * size v := by
  simp [size,mul_pow,mul_add]

theorem size_affine (hv : v ≠ 0) (hp : point v = p) (hi : p.rep i ≠ 0) :
    Real.log (size v) = fs (affine i p) + Real.log (‖v i‖^2) := by
  have hn := pow_pos (norm_pos_iff.mpr ((digit_iff hv hp).mp hi)) 2
  rw [affine_eq hv hp,fs,norm_div,div_pow,← Real.log_mul (by positivity) hn.ne',
    add_mul,div_mul_cancel₀ _ hn.ne',one_mul]
  congr 1
  fin_cases i
  · rfl
  · exact add_comm _ _

theorem analytic_eval {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {a : E} {u : E → Digit → F}
    (hu : AnalyticAt ℂ u a) (i : Digit) : AnalyticAt ℂ (fun z => u z i) a :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Digit => F) i).analyticAt _ |>.comp hu

def Lifts (v : CPhase → Vec) (a : CPhase → PLine) (x : CPhase) :=
  AnalyticAt ℂ v x ∧ ∀ᶠ z in 𝓝 x, v z ≠ 0 ∧ point (v z) = a z

namespace Lifts

variable {a : CPhase → PLine} {G : CPhase → Vec}

theorem cont (hg : Lifts G a x) : ContinuousAt a x :=
  ((point_cont hg.2.self_of_nhds.1).comp hg.1.continuousAt).congr_of_eventuallyEq
    (hg.2.mono fun _ hh => hh.2.symm)

theorem affine_hol (hg : Lifts G a x) (hi : (a x).rep i ≠ 0) :
    AnalyticAt ℂ (affine i ∘ a) x := by
  have hn := (digit_iff hg.2.self_of_nhds.1 hg.2.self_of_nhds.2).mp hi
  exact ((analytic_eval hg.1 (i+1)).div (analytic_eval hg.1 i) hn).congr
    (hg.2.mono fun _ hy => (affine_eq hy.1 hy.2 i).symm)

theorem potential (hg : Lifts G a x) (hi : (a x).rep i ≠ 0) :
    leviForm (fun z => Real.log (size (G z))) x =
    leviForm (fs ∘ (affine i ∘ a)) x := by
  have hn := (digit_iff hg.2.self_of_nhds.1 hg.2.self_of_nhds.2).mp hi
  have he : (fun z => Real.log (size (G z))) =ᶠ[𝓝 x]
      (fs ∘ (affine i ∘ a)) + (fun z => Real.log (‖G z i‖^2)) := by
    filter_upwards [hg.2,hg.cont.tendsto.eventually (nonvanishing hi)] with y hy h'
    exact size_affine hy.1 hy.2 h'
  have ha := analytic_eval hg.1 i
  have hd : ContDiffAt ℝ 2 (fun z => Real.log (‖G z i‖^2)) x :=
    ((ha.contDiffAt.restrict_scalars ℝ).norm_sq ℝ).log
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
  rw [leviForm_congr_of_eventuallyEq he,leviForm_add
    (cd_fs.contDiffAt.comp x ((hg.affine_hol hi).contDiffAt.restrict_scalars ℝ)) hd,
    leviForm_log_norm_sq_eq_zero ha.contDiffAt hn,add_zero]

end Lifts

structure Pencil (s : Param) where
  val : Surface s → PLine
  lift : ∀ ⦃j x⦄, HolAt j x → ∃ v, Lifts v (val ∘ j) x

namespace Pencil

instance : CoeFun (Pencil s) fun _ => Surface s → PLine := ⟨val⟩

variable {j : CPhase → Surface s} (f : Pencil s)

theorem hol (hj : HolAt j x) (hi : (f (j x)).rep i ≠ 0) :
    AnalyticAt ℂ (affine i ∘ (f ∘ j)) x :=
  (f.lift hj).choose_spec.affine_hol hi

theorem cont (h : Penteract.Good s) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro q
  obtain ⟨D,k,u,hu,hk,rfl⟩ := Geometry.atlas h q
  rw [ContinuousAt,← hk.map_nhds hu,tendsto_map'_iff]
  exact (f.lift (hk.analytic _ hu)).choose_spec.cont

def pre {T : Surface t → Surface s} (h : RegularMap T) : Pencil t :=
  ⟨f ∘ T,fun _ _ hj => f.lift (hj.post h)⟩

def left (s : Param) (i : Digit) : Pencil s where
  val := fun p => p.val.1 i
  lift := by
    rintro j u ⟨v,hv,h⟩
    refine ⟨_,analytic_eval (((ContinuousLinearMap.fst ℂ VPair VPair).analyticAt _).comp hv) i,?_⟩
    filter_upwards [h] with z hz
    exact ⟨hz.first i,congrFun (congrArg Prod.fst hz.eq) i⟩

def right (s : Param) (i : Digit) : Pencil s where
  val := fun p => p.val.2 i
  lift := by
    rintro j u ⟨v,hv,h⟩
    refine ⟨_,analytic_eval (((ContinuousLinearMap.snd ℂ VPair VPair).analyticAt _).comp hv) i,?_⟩
    filter_upwards [h] with z hz
    exact ⟨hz.second i,congrFun (congrArg Prod.snd hz.eq) i⟩

end Pencil
end K3HermanRings.Intersection
end
