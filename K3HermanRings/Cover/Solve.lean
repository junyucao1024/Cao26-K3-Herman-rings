module

public import K3HermanRings.Cover.Block
import Mathlib.Tactic

/-! # A monic equation and an affine-linear kernel coordinate -/

@[expose] public noncomputable section

namespace K3HermanRings.Cover.Block

variable {R : Type} [CommRing R] {M : Block R}

theorem two_minors {x c d : PairVec R} (h : IsUnit (wedge c d)) :
    x = 0 ↔ wedge x c = 0 ∧ wedge x d = 0 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨hc,hd⟩
    have he : wedge c d • x = wedge x d • c - wedge x c • d := by
      funext i
      fin_cases i <;> simp [wedge] <;> ring
    apply h.smul_eq_zero.mp
    rw [he,hc,hd,zero_smul,zero_smul,sub_zero]

theorem Patch.eliminate (h : M.Patch) (t v : R) :
    M.eq t v = 0 ↔ M.constant + t * M.linear + t^2 * M.leading = 0 ∧
      (wedge M.a M.d + t * M.leading) + v * M.pivot = 0 := by
  have hh : wedge ((1:R) • M.c + t • M.d) M.d = M.pivot := by
    rw [left_combo,wedge_self,mul_zero,add_zero,one_mul,pivot]
  have hp := hh.symm ▸ h.second
  rw [two_minors (c := (1:R) • M.c + t • M.d) (d := M.d) hp]
  rw [eq,homogeneous,left_combo,wedge_self,M.resultant,left_combo,hh,left_combo]
  simp [leading]

variable (M) in
def a₀ := -M.constant * Ring.inverse M.leading

variable (M) in
def a₁ := -M.linear * Ring.inverse M.leading

variable (M) in
def other (t : R) := -(wedge M.a M.d + t * M.leading) * Ring.inverse M.pivot

theorem Patch.leading_mul (h : M.Patch) :
    M.a₀ * M.leading = -M.constant ∧ M.a₁ * M.leading = -M.linear := by
  simp [a₀,a₁,mul_assoc,Ring.inverse_mul_cancel _ h.first]

theorem Patch.other_mul (h : M.Patch) (t : R) :
    M.other t * M.pivot = -(wedge M.a M.d + t * M.leading) := by
  rw [other,mul_assoc,Ring.inverse_mul_cancel _ h.second,mul_one]

theorem Patch.solve (h : M.Patch) (t v : R) :
    M.eq t v = 0 ↔ t*t = M.a₀ + M.a₁*t ∧ v = M.other t := by
  rw [h.eliminate]
  constructor
  · rintro ⟨he,hv⟩
    constructor
    · apply h.first.mul_right_cancel
      linear_combination he - h.leading_mul.1 - t * h.leading_mul.2
    · apply h.second.mul_right_cancel
      linear_combination hv - h.other_mul t
  · rintro ⟨he,rfl⟩
    constructor
    · linear_combination M.leading * he + h.leading_mul.1 + t * h.leading_mul.2
    · rw [h.other_mul,add_neg_cancel]

variable (M) in
abbrev AlgebraRing := QuadraticAlgebra R M.a₀ M.a₁

variable (M) in
abbrev Points := {p : R × R // M.eq p.1 p.2 = 0}

def Patch.rootEquiv (h : M.Patch) : M.Points ≃
    {t : R // t*t = M.a₀ • (1:R) + M.a₁ • t} where
  toFun p := ⟨p.val.1,by simpa using ((h.solve _ _).mp p.property).1⟩
  invFun t := ⟨(t.val,M.other t.val),(h.solve _ _).mpr ⟨by simpa using t.property,rfl⟩⟩
  left_inv p := Subtype.ext (Prod.ext rfl ((h.solve _ _).mp p.property).2.symm)
  right_inv _ := rfl

def Patch.algebraEquiv (h : M.Patch) :
    M.Points ≃ (M.AlgebraRing →ₐ[R] R) := h.rootEquiv.trans QuadraticAlgebra.lift

end K3HermanRings.Cover.Block
end
