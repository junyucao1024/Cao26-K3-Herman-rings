module

public import K3HermanRings.Cover.BaseChart
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic

/-!
# Finite flat presentations on the base of each projection

The open subsets have real equations. We check that they cover all
geometric points and identify the equations over the localization.
The representation theorem applies to every algebra over that ring.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Cover

open Penteract Projective MvPolynomial

structure OpenData where
  e : Indices
  i : Fin 3
  j : Fin 3

abbrev Plane := MvPolynomial Digit ℝ

namespace OpenData

variable (D : OpenData) (s : Param)

def generic : Block Plane := block s D.e D.i D.j X

def den := (D.generic s).leading * (D.generic s).pivot

abbrev Base := Localization.Away (D.den s)

def table := (D.generic s).change (algebraMap Plane (D.Base s))

theorem patch : (D.table s).Patch := by
  have hu : IsUnit (algebraMap Plane (D.Base s) (D.den s)) :=
    IsLocalization.Away.algebraMap_isUnit _
  change IsUnit (algebraMap Plane (D.Base s)
    ((D.generic s).leading * (D.generic s).pivot)) at hu
  rw [map_mul,IsUnit.mul_iff] at hu
  constructor
  · rw [table,Block.change_leading]; exact hu.1
  · rw [table,Block.change_pivot]; exact hu.2

theorem eval_generic (y : Vec) :
    (D.generic s).change (aeval y).toRingHom = block s D.e D.i D.j y := by
  rw [generic,map_block]
  simp [Function.comp_def]

theorem contains (y : Vec) : aeval y (D.den s) ≠ 0 ↔ (block s D.e D.i D.j y).Patch := by
  rw [← D.eval_generic,den,map_mul,← isUnit_iff_ne_zero,IsUnit.mul_iff]
  constructor
  · rintro ⟨ha,hb⟩
    constructor
    · rw [Block.change_leading]; exact ha
    · rw [Block.change_pivot]; exact hb
  · rintro ⟨ha,hb⟩
    rw [Block.change_leading] at ha
    rw [Block.change_pivot] at hb
    exact ⟨ha,hb⟩

def specialize (y : Vec) (h : aeval y (D.den s) ≠ 0) : D.Base s →ₐ[ℝ] ℂ :=
  IsLocalization.Away.liftAlgHom _ (isUnit_iff_ne_zero.mpr h)

def coords : PairVec (D.Base s) := algebraMap Plane (D.Base s) ∘ X

theorem specialize_coords (y : Vec) (h : aeval y (D.den s) ≠ 0) :
    D.specialize s y h ∘ D.coords s = y := by
  funext k
  change IsLocalization.Away.lift (D.den s) (g := (aeval y).toRingHom)
    (isUnit_iff_ne_zero.mpr h) (algebraMap Plane (D.Base s) (X k)) = y k
  rw [IsLocalization.Away.lift_eq]
  exact aeval_X y _

theorem table_eq : D.table s = block s D.e D.i D.j (D.coords s) :=
  map_block (IsScalarTower.toAlgHom ℝ Plane (D.Base s)) s D.e D.i D.j X

theorem finite_free :
    Module.Finite (D.Base s) (D.table s).AlgebraRing ∧
    Module.Free (D.Base s) (D.table s).AlgebraRing ∧
    Module.Flat (D.Base s) (D.table s).AlgebraRing ∧
    Nonempty (Module.Basis (Fin 2) (D.Base s) (D.table s).AlgebraRing) :=
  finite_flat _ _

variable (S : Type) [CommRing S] [Algebra (D.Base s) S]

def character :
    ((D.table s).change (algebraMap (D.Base s) S)).Points ≃
      ((D.table s).AlgebraRing →ₐ[D.Base s] S) := (D.patch s).represent S

theorem evaluates (p : ((D.table s).change (algebraMap (D.Base s) S)).Points) :
    D.character s S p QuadraticAlgebra.omega = p.val.1 := (D.patch s).evaluation S p

variable [Algebra ℝ S] [IsScalarTower ℝ (D.Base s) S]

theorem equations (r t u v : S) :
    ((D.table s).change (algebraMap (D.Base s) S)).homogeneous r t u v =
      sectionPair s D.e (algebraMap (D.Base s) S ∘ D.coords s)
        (combo D.i r t) (combo D.j u v) := by
  rw [D.table_eq,← homogeneous_eq]
  exact congrArg (fun M : Block S => M.homogeneous r t u v)
    (map_block (IsScalarTower.toAlgHom ℝ (D.Base s) S) s D.e D.i D.j _)

theorem solutions {r t u v : S} (hr : IsCoprime r t) (hu : IsCoprime u v) :
    sectionPair s D.e (algebraMap (D.Base s) S ∘ D.coords s)
      (combo D.i r t) (combo D.j u v) = 0 ↔
    IsUnit r ∧ IsUnit u ∧
      ((D.table s).change (algebraMap (D.Base s) S)).eq
        (Block.dehom r t) (Block.dehom u v) = 0 := by
  rw [← D.equations]
  exact ((D.patch s).change _).homogeneous_iff hr hu

end OpenData

theorem open_cover {s : Param} (h : Good s) (σ : Equiv.Perm Slot) (p : PPair) :
    ∃ (D : OpenData) (y : Vec), proj (fixed D.e y) = p ∧
      aeval y (D.den (relabel s σ)) ≠ 0 := by
  obtain ⟨e,y,he⟩ := choose_fixed p
  obtain ⟨i,j,hij⟩ := patch_at _ (h.relabel σ) e y
  exact ⟨⟨e,i,j⟩,y,he,((OpenData.mk e i j).contains _ y).mpr hij⟩

end K3HermanRings.Cover
end
