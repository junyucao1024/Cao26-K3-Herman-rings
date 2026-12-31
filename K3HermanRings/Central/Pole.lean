module

public import K3HermanRings.Central.Rank
public import K3HermanRings.Cover.Determinant
import Mathlib.Tactic

/-! # The Jacobian is zero at the common complex pole -/

@[expose] public noncomputable section

namespace K3HermanRings.Central

open Projective Model Penteract Graph Set Filter Metric
open scoped Topology Real



open Geometry Cover

def polar : PairFrame where
  x _ := pole
  m _ := ![0,1]
  good _ := by simp [det,pole]

def frame : Frame := ⟨polar,polar⟩

theorem singular (t : Phase) :
    frame.sectionAt (central t) 0 = 0 ∧ frame.J (central t) 0 = 0 := by
  have hz (x : ℂ) : ![x,(0:ℂ)] = 0 ↔ x = 0 := by
    simp only [funext_iff,Fin.forall_fin_two]
    simp
  have hv : ![(0:ℂ),0] = 0 := (hz 0).mpr rfl
  constructor
  · simp [Frame.sectionAt,frame,eqns,equations_central,show polar.x = fun _ => pole from rfl,hv]
  have hi (i : Digit) : frame.J (central t) 0 (basis i,0) = 0 := by
    revert i
    rw [Fin.forall_fin_two]
    constructor
    · rw [frame.first]
      simp [dx,Cover.pencil,frame,eqns,equations_central,show polar.x = fun _ => pole from rfl,hv]
    · rw [frame.second]
      simp [dz,Cover.pencil,frame,eqns,equations_central,show polar.x = fun _ => pole from rfl,hv]
  have hj (i : Digit) : frame.J (central t) 0 (0,basis i) = 0 := by
    revert i
    rw [Fin.forall_fin_two]
    constructor
    · rw [frame.third,dx,Cover.pencil,transpose_eqns]
      simp [frame,eqns,equations_central,show polar.x = fun _ => pole from rfl,hv]
    · rw [frame.fourth,dz,Cover.pencil,transpose_eqns]
      simp [frame,eqns,equations_central,show polar.x = fun _ => pole from rfl,hv]
  apply ContinuousLinearMap.ext
  rintro ⟨x,y⟩
  have he : (x,y) = x 0 • (basis 0,(0:Vec)) + x 1 • (basis 1,(0:Vec)) +
      y 0 • ((0:Vec),basis 0) + y 1 • ((0:Vec),basis 1) := by
    ext i <;> simp [← expand_basis]
  change frame.J _ _ (x,y) = (0:Vec)
  rw [he]
  simp only [map_add,map_smul,hi,hj,smul_zero,zero_add]

end K3HermanRings.Central
end
