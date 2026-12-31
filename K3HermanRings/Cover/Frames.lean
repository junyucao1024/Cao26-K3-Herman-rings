module

public import K3HermanRings.Numerals
public import K3HermanRings.Cover.BaseChange
import Mathlib.Tactic

/-!
# Choosing coordinates defined over the reals

Three fixed possible points at infinity suffice in each moving factor.
A nonzero binary quadratic cannot vanish at all three.
-/

@[expose] public noncomputable section

open scoped K3HermanRings.Numerals

namespace K3HermanRings.Cover

open Model Projective

def infinityPt {R : Type} [CommRing R] (j : Fin 3) : PairVec R :=
  ![basis 0,basis 1,basis 0 + basis 1] j

def originPt {R : Type} [CommRing R] (j : Fin 3) : PairVec R :=
  ![basis 1,basis 0,basis 0] j

theorem frame_units (R : Type) [CommRing R] (j : Fin 3) :
    IsUnit (Block.wedge (originPt j : PairVec R) (infinityPt j)) := by
  fin_cases j <;> simp [Block.wedge,originPt,infinityPt]

theorem frame_independent (j : Fin 3) : det (originPt j) (infinityPt j) ≠ 0 :=
  (frame_units ℂ j).ne_zero

theorem map_infinity {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j : Fin 3) :
    f ∘ infinityPt j = infinityPt j := by
  funext i
  fin_cases j <;> simp [infinityPt,apply_ite f]

theorem map_origin {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j : Fin 3) :
    f ∘ originPt j = originPt j := by
  funext i
  fin_cases j <;> simp [originPt,apply_ite f]

variable {F : System}

theorem Proper.choose_infinity (h : Proper F) : ∃ j, quad F (infinityPt j) ≠ 0 := by
  by_contra! hn
  obtain ⟨v,hv⟩ := h.quad_nonzero
  have h₀ : quad F (basis 0) = 0 := hn 0
  have h₁ : quad F (basis 1) = 0 := hn 1
  have h₂ : quad F (basis 0 + basis 1) = 0 := hn 2
  have hp := h.toBilinear.quad_expand (basis 0) (basis 1) 1 1
  have hh : polar F (basis 0) (basis 1) = 0 := by simpa [h₀,h₁,h₂] using hp.symm
  apply hv
  rw [expand_basis v,h.toBilinear.quad_expand,h₀,h₁,hh]
  ring

theorem Proper.transpose (h : Proper F) : Proper (fun z x => F x z) := by
  refine ⟨⟨fun a b x u z => h.right a b z x u,fun a b x z v => h.left a b z v x⟩,
    h.second,h.first,?_⟩
  intro t ht
  obtain ⟨x,z,hxz⟩ := h.span t ht
  exact ⟨z,x,hxz⟩

def frameBlock (F : System) (i j : Fin 3) : Block ℂ :=
  ⟨F (originPt i) (originPt j),F (infinityPt i) (originPt j),
   F (originPt i) (infinityPt j),F (infinityPt i) (infinityPt j)⟩

theorem Proper.frame (h : Proper F) : ∃ i j, (frameBlock F i j).Patch := by
  obtain ⟨i,hi⟩ := h.choose_infinity
  obtain ⟨j,hj⟩ := h.transpose.choose_infinity
  refine ⟨i,j,⟨?_,?_⟩⟩
  · change IsUnit (det (F (infinityPt i) (originPt j)) (F (infinityPt i) (infinityPt j)))
    rw [h.toBilinear.minor]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (frame_independent j) hi)
  · let G (z x : Vec) := F x z
    change IsUnit (det (G (infinityPt j) (originPt i)) (G (infinityPt j) (infinityPt i)))
    rw [show det (G _ _) (G _ _) = _ from
      h.transpose.toBilinear.minor (infinityPt j) (originPt i) (infinityPt i)]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (frame_independent i) hj)

end K3HermanRings.Cover
end
