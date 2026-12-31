module

public import K3HermanRings.Intersection.Pencil
public import K3HermanRings.Cover.Discriminant
import Mathlib.Tactic

/-!
# The double-cover push–pull formula on binary sections

The quadratic resultant is proportional to the product of the two
linear equations of the roots in the moving projective line. The
proof includes double roots and makes no choice of an ordering.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Intersection

open Projective Cover Penteract Deck Model

def factors (x y v : Vec) := det x v * det y v

variable {F : System} {x y u : Vec}

theorem factor_binary (h : Proper F) (hx : x ≠ 0) (hy : y ≠ 0)
    (h₀ : quad F x = 0) (h₁ : quad F y = 0)
    (hroot : ∀ v, quad F v = 0 → factors x y v = 0)
    (hu : quad F u ≠ 0) :
    factors x y u ≠ 0 ∧ ∀ v, quad F v * factors x y u = quad F u * factors x y v := by
  have hnx : det x u ≠ 0 := by
    intro he
    obtain ⟨a,ha⟩ := (det_span hx).mp (show det u x = 0 by rw [det_swap,he,neg_zero])
    apply hu
    rw [← ha,← add_zero (a • x),← zero_smul ℂ u,h.toBilinear.quad_expand,h₀]
    ring
  have hp : polar F x u * det y u = quad F u * det y x := by
    by_cases hz : polar F x u = 0
    · obtain ⟨a,b,rfl⟩ := decompose hnx y
      rw [h.toBilinear.quad_expand,h₀,hz] at h₁
      simp [hu] at h₁
      simp [h₁,hz,det_smul_left]
    · let z := quad F u • x + (-polar F x u) • u
      have he : quad F z = 0 := by
        rw [show z = quad F u • x + (-polar F x u) • u from rfl,h.toBilinear.quad_expand,h₀]
        ring
      have hn : det x z ≠ 0 := by
        simp [z,det_add_right,det_smul_right,hz,hnx,-neg_smul]
      have hy := (mul_eq_zero.mp (hroot z he)).resolve_left hn
      rw [show z = quad F u • x + (-polar F x u) • u from rfl,det_add_right,det_smul_right,det_smul_right] at hy
      linear_combination -hy
  have hprop (v : Vec) : quad F v * factors x y u = quad F u * factors x y v := by
    obtain ⟨a,b,rfl⟩ := decompose hnx v
    rw [h.toBilinear.quad_expand,h₀,factors,factors,det_add_right,det_add_right,
      det_smul_right,det_smul_right,det_smul_right,det_smul_right,det_self]
    linear_combination a * b * det x u * hp
  refine ⟨?_,hprop⟩
  by_contra hn
  have he : det y u = 0 := (mul_eq_zero.mp hn).resolve_left hnx
  have hh : det y x = 0 := (mul_eq_zero.mp (hp.symm.trans (by rw [he,mul_zero]))).resolve_left hu
  have hzero : y = 0 := by
    have hr := det_formula x u y
    rw [he,det_swap x y,hh,neg_zero,zero_smul,zero_smul,add_zero] at hr
    exact (smul_eq_zero.mp hr).resolve_left hnx
  exact hy hzero

end K3HermanRings.Intersection
end
