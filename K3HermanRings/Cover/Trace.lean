module

public import K3HermanRings.Cover.Coordinate
public import Mathlib.Algebra.QuadraticAlgebra.BaseChange
public import Mathlib.Algebra.QuadraticAlgebra.AlgHom
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic

/-!
# Finite flat quadratic algebras and their canonical involution

The conjugation on the quadratic algebra is the trace minus the
identity. On the geometric fiber this operation agrees with the
projective exchange, including at ramification.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Cover

open QuadraticAlgebra

section ArbitraryBase

variable {R S : Type*} [CommRing R] [CommRing S] {a b : R}

theorem finite_flat (a b : R) :
    Module.Finite R (QuadraticAlgebra R a b) ∧ Module.Free R (QuadraticAlgebra R a b) ∧
      Module.Flat R (QuadraticAlgebra R a b) ∧
      Nonempty (Module.Basis (Fin 2) R (QuadraticAlgebra R a b)) :=
  ⟨inferInstance,inferInstance,inferInstance,⟨basis a b⟩⟩

theorem trace_flip (z : QuadraticAlgebra R a b) :
    starAlgEquiv z = algebraMap R _ (trace z) - z := star_eq _

theorem trace_properties (a b : R) :
    Function.Involutive (starAlgEquiv : QuadraticAlgebra R a b → QuadraticAlgebra R a b) :=
  fun z => star_star z

theorem trace_base_change (f : R →+* S) (z : QuadraticAlgebra R a b) :
    mapRingHom f a b (star z) = star (mapRingHom f a b z) := by
  ext
  · change f (z.re + b * z.im) = f z.re + f b * f z.im
    rw [map_add,map_mul]
  · change f (-z.im) = -f z.im
    rw [map_neg]

theorem quadratic_base_change (S : Type*) [CommRing S] [Algebra R S] (a b : R) :
    Nonempty (TensorProduct R S (QuadraticAlgebra R a b) ≃ₐ[S]
      QuadraticAlgebra S (algebraMap R S a) (algebraMap R S b)) := ⟨baseChangeEquiv S a b⟩

end ArbitraryBase

namespace Coordinate

variable {F : System} (C : Coordinate F)

abbrev Ring := QuadraticAlgebra ℂ C.a C.b
abbrev Character := C.Ring →ₐ[ℂ] ℂ

theorem length : Module.finrank ℂ C.Ring = 2 := finrank_eq_two _ _

def toRoot : C.Character ≃ C.Root := QuadraticAlgebra.lift.symm

def points (h : Proper F) : C.Character ≃ ↥(Fiber F) := C.toRoot.trans (C.equiv h)

def flip (p : C.Character) : C.Character := p.comp starAlgEquiv.toAlgHom

theorem toRoot_flip (p : C.Character) : (C.toRoot (C.flip p)).val = C.b - (C.toRoot p).val := by
  change p (star (omega : C.Ring)) = C.b - p omega
  rw [star_eq,trace_omega,map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply]

theorem right_root {p q : C.Character} (hn : p ≠ q) : q = C.flip p := by
  apply C.toRoot.injective
  apply Subtype.ext
  rw [C.toRoot_flip]
  have he := (C.toRoot p).property
  have he' := (C.toRoot q).property
  simp only [smul_eq_mul,mul_one] at he he'
  have hh : ((C.toRoot p).val - (C.toRoot q).val) *
      ((C.toRoot p).val + (C.toRoot q).val - C.b) = 0 := by
    linear_combination he - he'
  have hne : (C.toRoot p).val ≠ (C.toRoot q).val := fun h =>
    hn (C.toRoot.injective (Subtype.ext h))
  exact eq_sub_of_add_eq' (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hne)))

theorem exchange_eq_trace (h : Proper F) (p : C.Character) :
    exchange (Fiber F) (C.points h p).val = (C.points h (C.flip p)).val := by
  apply Exchanges.value
  refine ⟨(C.points h _).property,?_⟩
  intro v hv hn
  obtain ⟨q,hq⟩ := (C.points h).surjective ⟨v,hv⟩
  have hn' : p ≠ q := by
    rintro rfl
    exact hn (congrArg Subtype.val hq)
  rw [← C.right_root hn']
  exact (congrArg Subtype.val hq).symm

theorem fixed (p : C.Character) :
    C.flip p = p ↔ C.b = 2 * (C.toRoot p).val := by
  have hh : C.toRoot (C.flip p) = C.toRoot p ↔
      (C.toRoot (C.flip p)).val = (C.toRoot p).val := ⟨fun h => congrArg Subtype.val h,Subtype.ext⟩
  rw [← C.toRoot.injective.eq_iff,hh,C.toRoot_flip,sub_eq_iff_eq_add,two_mul]

theorem ramification (p : C.Character) (hp : C.flip p = p) :
    ∃ n : C.Ring, n ≠ 0 ∧ n ^ 2 = 0 := by
  let t := (C.toRoot p).val
  have he : t*t = C.a + C.b*t := by simpa [t] using (C.toRoot p).property
  have hh : C.b = 2*t := (C.fixed p).mp hp
  refine ⟨omega - algebraMap ℂ _ t,?_,?_⟩
  · intro h
    simpa using congrArg QuadraticAlgebra.im h
  · rw [sq]
    ext
    · simp
      linear_combination -he - t * hh
    · simp [hh]
      ring

end Coordinate
end K3HermanRings.Cover
end
