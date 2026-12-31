module

public import K3HermanRings.Projective.Pair
public import K3HermanRings.Phase.Annulus
import Mathlib.Tactic

/-!
# The Cayley coordinate on the projective line

The coordinate (v₀ + i v₁) / (v₀ - i v₁) sends the real structure to
inversion in the unit circle. The two missing projective points are
handled by the nonvanishing hypothesis.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Projective

open Model Filter
open scoped Topology Real

def plus (x : Vec) : ℂ := x 0 + x 1 * Complex.I
def minus (x : Vec) : ℂ := x 0 - x 1 * Complex.I
def quotient (x : Vec) := plus x / minus x
def ratio (p : PLine) := quotient p.rep
def direction (z : ℂ) := point (cayley z)

theorem plus_angle (z : ℂ) : plus (cayley z) = Complex.exp (π * z * Complex.I) := by
  rw [Complex.exp_mul_I]
  rfl

theorem minus_angle (z : ℂ) : minus (cayley z) = Complex.exp (-(π * z * Complex.I)) := by
  rw [← neg_mul,Complex.exp_mul_I,Complex.sin_neg,Complex.cos_neg,neg_mul,← sub_eq_add_neg]
  rfl

theorem ratio_point {v : Vec} (hv : v ≠ 0) : ratio (point v) = quotient v := by
  obtain ⟨a,ha,he⟩ := represents hv rfl
  have h₁ : plus (a • v) = a * plus v := by
    simp only [plus,Pi.smul_apply,smul_eq_mul]; ring
  have h₂ : minus (a • v) = a * minus v := by
    simp only [minus,Pi.smul_apply,smul_eq_mul]; ring
  rw [ratio,he,quotient,h₁,h₂,mul_div_mul_left _ _ ha]
  rfl

@[simp] theorem ratio_direction (z : ℂ) : ratio (direction z) = circleExp z := by
  rw [direction,ratio_point (cayley_ne _),quotient,plus_angle,minus_angle,← Complex.exp_sub,circleExp]
  congr 1
  ring

variable {v w : Vec} {p q : PLine}

theorem denomin_ne (h : quotient v ≠ 0) : minus v ≠ 0 := by
  intro he
  exact h (by rw [quotient,he,div_zero])

theorem quotient_det (hv : quotient v ≠ 0) (hw : quotient w ≠ 0)
    (he : quotient v = quotient w) : det v w = 0 := by
  have hh := (div_eq_div_iff (denomin_ne hv) (denomin_ne hw)).mp he
  apply mul_left_cancel₀ (show -2 * Complex.I ≠ 0 from
    mul_ne_zero (by norm_num) Complex.I_ne_zero)
  unfold plus minus at hh
  unfold det
  linear_combination hh

theorem ratio_inj (hp : ratio p ≠ 0) (he : ratio p = ratio q) : p = q := by
  have hq : ratio q ≠ 0 := he ▸ hp
  have h := (point_eq p.rep_ne_zero q.rep_ne_zero).mpr (quotient_det hp hq he)
  rwa [point_rep,point_rep] at h

theorem direction_eq (x y : ℂ) :
    direction x = direction y ↔ circleExp x = circleExp y := by
  rw [← ratio_direction,← ratio_direction]
  exact ⟨congrArg ratio,ratio_inj (by simp)⟩

@[fun_prop] theorem plus_diff : Differentiable ℂ plus := by unfold plus; fun_prop
@[fun_prop] theorem minus_diff : Differentiable ℂ minus := by unfold minus; fun_prop

theorem quotient_diff (hv : quotient v ≠ 0) : DifferentiableAt ℂ quotient v :=
  by unfold quotient; fun_prop (disch := exact denomin_ne hv)

theorem ratio_cont (hp : ratio p ≠ 0) : ContinuousAt ratio p := by
  have he : ratio ∘ point =ᶠ[𝓝 p.rep] quotient := by
    filter_upwards [continuousAt_id.eventually_ne p.rep_ne_zero] with v hv
    exact ratio_point hv
  have ht := (quotient_diff hp).continuousAt.congr_of_eventuallyEq he
  rw [ContinuousAt,← point_rep p,← point_nhds p.rep_ne_zero,tendsto_map'_iff]
  exact ht

@[simp] theorem conjugate_direction (z : ℂ) :
    conjugate (direction z) = direction (star z) := by
  rw [direction,conjugate_point (cayley_ne _),← cayley_star,direction]

theorem real_rep (hp : conjugate p = p) : ∃ v, v ≠ 0 ∧ point v = p ∧ star v = v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp p.rep_ne_zero
  let v := normRep i p
  have hv : v i = 1 := inv_mul_cancel₀ hi
  have hn : v ≠ 0 := rep_ne (hv.trans_ne one_ne_zero)
  have he := normRep_eq hi
  refine ⟨v,hn,he,?_⟩
  have hh : point (star v) = point v := by
    rw [← conjugate_point hn,show point v = p from he,hp]
  obtain ⟨a,ha⟩ := (det_span hn).mp ((point_eq (star_ne_zero.mpr hn) hn).mp hh)
  have hu : a = 1 := by simpa [hv] using congrFun ha i
  rw [← ha,hu,one_smul]

theorem real_ratio (hp : conjugate p = p) : ‖ratio p‖ = 1 := by
  obtain ⟨v,hv,rfl,he⟩ := real_rep hp
  have hh : star (plus v) = minus v := by
    have h₀ : star (v 0) = v 0 := congrFun he 0
    have h₁ : star (v 1) = v 1 := congrFun he 1
    rw [plus,star_add,star_mul,h₀,h₁,minus]
    simp [mul_comm,sub_eq_add_neg]
  have hn : plus v ≠ 0 := by
    intro h
    have hm : minus v = 0 := by rw [← hh,h,star_zero]
    unfold plus at h
    unfold minus at hm
    apply hv
    rw [funext_iff,Fin.forall_fin_two]
    constructor
    · change v 0 = 0
      linear_combination (h + hm)/2
    · change v 1 = 0
      apply mul_left_cancel₀ Complex.I_ne_zero
      linear_combination (h - hm)/2
  rw [ratio_point hv,quotient,norm_div,← hh,norm_star,div_self (norm_ne_zero_iff.mpr hn)]

end K3HermanRings.Projective
end
