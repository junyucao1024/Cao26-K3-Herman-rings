module

public import K3HermanRings.Central.Real
import Mathlib.Tactic

/-! # Sheet exchanges and the signs of the two central rotations -/

@[expose] public noncomputable section

namespace K3HermanRings.Central

open Projective Model Penteract Graph Set Filter Metric
open scoped Topology Real



variable {t : Phase} (ht : ∀ i, t i ≠ 0)

def flip : Bool × TwoTorus ≃ₜ Bool × TwoTorus where
  toFun x := (!x.1,x.2)
  invFun x := (!x.1,x.2)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := ((continuous_of_discreteTopology (f := Bool.not)).comp continuous_fst).prodMk
    continuous_snd
  continuous_invFun := ((continuous_of_discreteTopology (f := Bool.not)).comp continuous_fst).prodMk
    continuous_snd

def exchange (f : Bool × TwoTorus ≃ₜ RealFiber t) := (f.symm.trans flip).trans f

theorem exchange_step (f : Bool × TwoTorus ≃ₜ RealFiber t) (b : Bool) (z : TwoTorus) :
    exchange f (f (b,z)) = f (!b,z) := by
  simp [exchange,flip]

theorem squares (f : Bool × TwoTorus ≃ₜ RealFiber t) :
    Function.Involutive (exchange f) := by
  intro p
  obtain ⟨⟨b,z⟩,rfl⟩ := f.surjective p
  rw [exchange_step,exchange_step,Bool.not_not]

theorem free (f : Bool × TwoTorus ≃ₜ RealFiber t) (p) : exchange f p ≠ p := by
  obtain ⟨⟨b,z⟩,rfl⟩ := f.surjective p
  rw [exchange_step]
  simp

def first := exchange (atY ht)
def second := exchange (atX ht)
def action := (first ht).trans (second ht)

theorem first_y (p) : (first ht p).val.val.2 = p.val.val.2 := by
  obtain ⟨⟨b,y⟩,rfl⟩ := (atY ht).surjective p
  rw [first,exchange_step,atY_val,atY_val]

theorem second_x (p) : (second ht p).val.val.1 = p.val.val.1 := by
  obtain ⟨⟨b,x⟩,rfl⟩ := (atX ht).surjective p
  rw [second,exchange_step,atX_val,atX_val]

theorem change (b : Bool) (z : TwoTorus) :
    atY ht (b,z) = atX ht (b,z + tor (frequency (offset t b))) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [atY_val,atX_val,add_sub_cancel_right]

theorem first_angle (b : Bool) (z : TwoTorus) :
    first ht (atX ht (b,z)) =
      atX ht (!b,z + (if b then -tor (frequency t) else tor (frequency t))) := by
  have hh : atX ht (b,z) = atY ht (b,z - tor (frequency (offset t b))) := rfl
  have hz : frequency 0 = 0 := by ext; simp [frequency]
  rw [hh,first,exchange_step,change ht (!b)]
  cases b <;> simp [offset,hz,sub_eq_add_neg]

theorem rotation (b : Bool) (z : TwoTorus) :
    action ht (atX ht (b,z)) =
      atX ht (b,z + (if b then -tor (frequency t) else tor (frequency t))) := by
  rw [action,Homeomorph.trans_apply,first_angle,second,exchange_step,Bool.not_not]

end K3HermanRings.Central
end
