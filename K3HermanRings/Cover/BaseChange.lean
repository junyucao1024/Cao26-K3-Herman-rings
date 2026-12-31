module

public import K3HermanRings.Cover.Solve
import Mathlib.Tactic

/-!
# The solution functor on a principal open

For every algebra S over the coordinate ring, normalized S-points
are represented by the same free rank-two algebra. The forward
bijection is characterized by evaluation of the universal generator.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Cover.Block

variable {R S : Type} [CommRing R] [CommRing S] {M : Block R}

def change (M : Block R) (f : R →+* S) : Block S :=
  ⟨f ∘ M.a,f ∘ M.b,f ∘ M.c,f ∘ M.d⟩

variable (f : R →+* S)

theorem inverse_map {r : R} (hr : IsUnit r) : Ring.inverse (f r) = f (Ring.inverse r) := by
  apply (hr.map f).mul_left_cancel
  rw [Ring.mul_inverse_cancel _ (hr.map f),← map_mul,Ring.mul_inverse_cancel _ hr,map_one]

@[simp] theorem change_leading (M : Block R) : (M.change f).leading = f M.leading := by
  simp [change,leading,wedge]

@[simp] theorem change_pivot (M : Block R) : (M.change f).pivot = f M.pivot := by
  simp [change,pivot,wedge]

@[simp] theorem change_constant (M : Block R) : (M.change f).constant = f M.constant := by
  simp [change,constant,wedge]

@[simp] theorem change_linear (M : Block R) : (M.change f).linear = f M.linear := by
  simp [change,linear,wedge]

theorem Patch.change (h : M.Patch) : (M.change f).Patch :=
  ⟨by rw [change_leading]; exact h.first.map _,by rw [change_pivot]; exact h.second.map _⟩

theorem Patch.change_a₀ (h : M.Patch) : (M.change f).a₀ = f M.a₀ := by
  rw [a₀,change_leading,change_constant,inverse_map f h.first,a₀,map_mul,map_neg]

theorem Patch.change_a₁ (h : M.Patch) : (M.change f).a₁ = f M.a₁ := by
  rw [a₁,change_leading,change_linear,inverse_map f h.first,a₁,map_mul,map_neg]

theorem Patch.change_other (h : M.Patch) (t : R) : (M.change f).other (f t) = f (M.other t) := by
  rw [other,change_pivot,change_leading,inverse_map f h.second,other]
  simp [Block.change,wedge]

variable (S) [Algebra R S]

theorem Patch.universal (h : M.Patch) (t v : S) :
    (M.change (algebraMap R S)).eq t v = 0 ↔
      t*t = M.a₀ • (1:S) + M.a₁ • t ∧ v = (M.change (algebraMap R S)).other t := by
  rw [(h.change _).solve,h.change_a₀,h.change_a₁,Algebra.smul_def,Algebra.smul_def,mul_one]

def Patch.normalized (h : M.Patch) :
    (M.change (algebraMap R S)).Points ≃ {t : S // t*t = M.a₀ • (1:S) + M.a₁ • t} where
  toFun p := ⟨p.val.1,((h.universal S _ _).mp p.property).1⟩
  invFun t := ⟨(t.val,(M.change (algebraMap R S)).other t.val),(h.universal S _ _).mpr ⟨t.property,rfl⟩⟩
  left_inv p := Subtype.ext (Prod.ext rfl ((h.universal S _ _).mp p.property).2.symm)
  right_inv _ := rfl

def Patch.represent (h : M.Patch) :
    (M.change (algebraMap R S)).Points ≃ (M.AlgebraRing →ₐ[R] S) :=
  (h.normalized S).trans QuadraticAlgebra.lift

theorem Patch.evaluation (h : M.Patch) (p : (M.change (algebraMap R S)).Points) :
    h.represent S p QuadraticAlgebra.omega = p.val.1 := by
  rw [← QuadraticAlgebra.lift_symm_apply_coe,represent,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem Patch.dehom_iff (h : M.Patch) {s t u v : S} (hx : IsCoprime s t) (hz : IsCoprime u v) :
    (M.change (algebraMap R S)).homogeneous s t u v = 0 ↔
      IsUnit s ∧ IsUnit u ∧
      dehom s t * dehom s t = M.a₀ • (1:S) + M.a₁ • dehom s t ∧
      dehom u v = (M.change (algebraMap R S)).other (dehom s t) := by
  rw [(h.change _).homogeneous_iff hx hz,h.universal S]

end K3HermanRings.Cover.Block
end
