module

public import K3HermanRings.Cover.Trace
import Mathlib.Tactic

/-!
# Elimination over arbitrary commutative rings

A block records the four vector coefficients of the two bilinear
equations in a fixed pair of bases. We work on the open where both
determinants at infinity are units. The argument also works over
rings with nilpotents.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Cover

structure Block (R : Type) where
  a : PairVec R
  b : PairVec R
  c : PairVec R
  d : PairVec R

namespace Block

variable {R : Type} [CommRing R]

def wedge (x y : PairVec R) : R := x 0*y 1 - x 1*y 0

theorem left_combo (x y z : PairVec R) (u v : R) :
    wedge (u • x + v • y) z = u * wedge x z + v * wedge y z := by
  simp only [wedge,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem right_combo (x y z : PairVec R) (u v : R) :
    wedge x (u • y + v • z) = u * wedge x y + v * wedge x z := by
  simp only [wedge,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

@[simp] theorem wedge_self (x : PairVec R) : wedge x x = 0 := by unfold wedge; ring
@[simp] theorem wedge_zero_left (x : PairVec R) : wedge 0 x = 0 := by simp [wedge]
@[simp] theorem wedge_zero_right (x : PairVec R) : wedge x 0 = 0 := by simp [wedge]

theorem kernel_det {x y : PairVec R} {u v : R} (h : IsCoprime u v)
    (he : u • x + v • y = 0) : wedge x y = 0 := by
  obtain ⟨p,q,hpq⟩ := h
  have h₁ := left_combo x y y u v
  have h₂ := right_combo x x y u v
  simp only [he,wedge_self,wedge_zero_left,wedge_zero_right,mul_zero,zero_add,add_zero] at h₁ h₂
  linear_combination -p * h₁ - q * h₂ - wedge x y * hpq

variable (M : Block R)

def leading := wedge M.b M.d
def pivot := wedge M.c M.d
def linear := wedge M.a M.d + wedge M.b M.c
def constant := wedge M.a M.c
def swap : Block R := ⟨M.a,M.c,M.b,M.d⟩

structure Patch : Prop where
  first : IsUnit M.leading
  second : IsUnit M.pivot

theorem Patch.symm {M : Block R} (h : M.Patch) : M.swap.Patch := ⟨h.second,h.first⟩

def homogeneous (s t u v : R) :=
  u • (s • M.a + t • M.b) + v • (s • M.c + t • M.d)

theorem swap_eq (s t u v : R) :
    M.swap.homogeneous u v s t = M.homogeneous s t u v := by
  funext i
  simp only [homogeneous,swap,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem resultant (s t : R) :
    wedge (s • M.a + t • M.b) (s • M.c + t • M.d) =
      s ^ 2 * M.constant + s * t * M.linear + t ^ 2 * M.leading := by
  rw [left_combo,right_combo,right_combo,constant,linear,leading]
  ring

variable {M} {s t u v : R}

theorem Patch.first_unit (h : M.Patch) (hx : IsCoprime s t) (hz : IsCoprime u v)
    (he : M.homogeneous s t u v = 0) : IsUnit s := by
  have hk := kernel_det hz he
  rw [resultant] at hk
  apply (hx.pow_right (n := 2)).isUnit_of_dvd
  apply h.first.dvd_mul_right.mp
  refine ⟨-(s * M.constant + t * M.linear),?_⟩
  linear_combination hk

theorem Patch.units (h : M.Patch) (hx : IsCoprime s t) (hz : IsCoprime u v)
    (he : M.homogeneous s t u v = 0) : IsUnit s ∧ IsUnit u :=
  ⟨h.first_unit hx hz he,h.symm.first_unit hz hx ((M.swap_eq _ _ _ _).trans he)⟩

variable (M)

def eq (t v : R) := M.homogeneous 1 t 1 v

def dehom (s t : R) := Ring.inverse s * t

theorem rescale (s t u v : R) :
    M.homogeneous s (s*t) u (u*v) = (s*u) • M.eq t v := by
  funext i
  simp only [eq,homogeneous,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem normalization (hs : IsUnit s) (hu : IsUnit u) :
    M.homogeneous s t u v = 0 ↔ M.eq (dehom s t) (dehom u v) = 0 := by
  conv => rhs; rw [← (hs.mul hu).smul_eq_zero,← rescale]
  rw [dehom,dehom,← mul_assoc,Ring.mul_inverse_cancel _ hs,one_mul,← mul_assoc,
    Ring.mul_inverse_cancel _ hu,one_mul]

theorem Patch.homogeneous_iff {M : Block R} (h : M.Patch)
    (hx : IsCoprime s t) (hz : IsCoprime u v) :
    M.homogeneous s t u v = 0 ↔ IsUnit s ∧ IsUnit u ∧ M.eq (dehom s t) (dehom u v) = 0 := by
  constructor
  · intro he
    obtain ⟨hs,hu⟩ := h.units hx hz he
    exact ⟨hs,hu,(M.normalization hs hu).mp he⟩
  · rintro ⟨hs,hu,he⟩
    exact (M.normalization hs hu).mpr he

end Block
end K3HermanRings.Cover
end
