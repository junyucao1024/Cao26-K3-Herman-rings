module

public import K3HermanRings.Algebraic.Affine
public import K3HermanRings.Segre.Multi
import Mathlib.Tactic

/-! # Segre minors and reconstruction over the standard projective opens -/

@[expose] public noncomputable section

namespace K3HermanRings.Segre

open Projective Geometry Cover Model Penteract Deck Intersection Set Filter
open scoped Topology

 

abbrev Axis := Fin 4
abbrev Index := Axis → Digit
abbrev Tensor := Index → ℂ
abbrev P15 := Projectivization ℂ Tensor

def pure (v : Axis → Vec) : Tensor := fun a => ∏ i, v i (a i)

def slice (z : Tensor) (a : Index) (i : Axis) : Vec := fun j => z (Function.update a i j)

/-- Quadratic equations, one family for each of the four flattenings. -/
def minors (z : Tensor) := ∀ (a b : Index) (i : Axis),
  z a * z b = slice z a i (b i) * slice z b i (a i)

def rest (v : Axis → Vec) (a : Index) (i : Axis) :=
  ∏ k ∈ Finset.univ.erase i, v k (a k)

theorem pure_val (v : Axis → Vec) (a : Index) (i : Axis) :
    pure v a = rest v a i * v i (a i) :=
  (Finset.prod_erase_mul _ _ (Finset.mem_univ _)).symm

theorem slice_val (v : Axis → Vec) (a : Index) (i : Axis) :
    slice (pure v) a i = rest v a i • v i :=
  Multi.slice_val v a i

theorem pure_minors (v : Axis → Vec) : minors (pure v) :=
  Multi.pure_minors v

theorem pure_ne {v : Axis → Vec} (hv : ∀ i, v i ≠ 0) : pure v ≠ 0 :=
  Multi.pure_ne hv

theorem recover_factors {z : Tensor} {a : Index} (ha : z a ≠ 0) :
    ∀ i, slice z a i ≠ 0 :=
  Multi.recover_factors ha

theorem replace {z : Tensor} (hm : minors z) (a b : Index) (S : Finset Axis) :
    z (S.piecewise b a) * z a ^ S.card = z a * ∏ i ∈ S, slice z a i (b i) :=
  Multi.replace hm a b S

theorem reconstruct {z : Tensor} (hm : minors z) {a : Index} (ha : z a ≠ 0) :
    pure (slice z a) = (z a ^ 3) • z :=
  Multi.reconstruct hm ha 3 (by simp [Axis])

theorem homogeneous {z : Tensor} (hm : minors z) (c : ℂ) : minors (c • z) :=
  Multi.homogeneous hm c

end K3HermanRings.Segre
end
