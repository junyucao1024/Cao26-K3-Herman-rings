module

public import K3HermanRings.Phase.Annulus
import Mathlib.Tactic

/-! # The compact group of rotations and the real torus -/

@[expose] public noncomputable section

namespace K3HermanRings

open Set Filter
open scoped Topology

def phaseExp (a : TwoTorus) := wind (cpx (Function.surjInv surjective_tor a))

@[simp] theorem phaseExp_tor (a : Phase) : phaseExp (tor a) = wind (cpx a) :=
  (wind_cpx_iff _ _).mpr (Function.surjInv_eq _ _)

theorem phaseExp_injective : Function.Injective phaseExp := by
  intro a b
  obtain ⟨x,rfl⟩ := surjective_tor a
  obtain ⟨y,rfl⟩ := surjective_tor b
  rw [phaseExp_tor,phaseExp_tor,wind_cpx_iff]
  exact id

theorem phaseExp_range : range phaseExp = core := by
  rw [← core_image]
  ext u
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨_,phaseExp_tor _⟩

@[fun_prop] theorem phaseExp_cont : Continuous phaseExp := by
  rw [(isOpenMap_tor.isQuotientMap continuous_tor surjective_tor).continuous_iff]
  simp only [Function.comp_def,phaseExp_tor]
  exact wind_cont.comp continuous_cpx

theorem phaseExp_mem (a : TwoTorus) : phaseExp a ∈ core := wind_core _

@[simp] theorem phaseExp_zero : phaseExp 0 = 1 := by
  rw [← tor_zero,phaseExp_tor,cpx_zero,wind_zero]

theorem phaseExp_add (a b : TwoTorus) : phaseExp (a+b) = phaseExp a * phaseExp b := by
  obtain ⟨x,rfl⟩ := surjective_tor a
  obtain ⟨y,rfl⟩ := surjective_tor b
  rw [← tor_add,phaseExp_tor,cpx_add,wind_add,phaseExp_tor,phaseExp_tor]

def spin (a : TwoTorus) (z : CPhase) := z * phaseExp a

theorem spin_wind (a : Phase) (z : CPhase) : spin (tor a) (wind z) = wind (z + cpx a) := by
  rw [spin,phaseExp_tor,wind_add]

theorem spin_radians (a : Phase) (z : CPhase) (i : Fin 2) :
    spin (tor a) z i = Complex.exp ((radians a i : ℂ) * Complex.I) * z i := by
  rw [spin,Pi.mul_apply,phaseExp_tor,mul_comm,wind,circleExp,cpx,radians]
  push_cast
  congr 2
  ring

theorem spin_phase (a b : TwoTorus) : spin a (phaseExp b) = phaseExp (b+a) :=
  (phaseExp_add _ _).symm

@[simp] theorem spin_zero (z : CPhase) : spin 0 z = z := by simp [spin]

theorem spin_add (a b : TwoTorus) (z : CPhase) :
    spin (a+b) z = spin a (spin b z) := by rw [spin,spin,spin,add_comm,phaseExp_add,mul_assoc]

theorem spin_cancel (a : TwoTorus) (z : CPhase) : spin (-a) (spin a z) = z := by
  rw [← spin_add,neg_add_cancel,spin_zero]

@[simp] theorem norm_spin (a : TwoTorus) (z : CPhase) (i : Digit) : ‖spin a z i‖ = ‖z i‖ := by
  rw [spin,Pi.mul_apply,norm_mul,phaseExp_mem a i,mul_one]

theorem spin_mem {r : ℝ} {z : CPhase} (a : TwoTorus) : spin a z ∈ annuli r ↔ z ∈ annuli r :=
  by simp [annuli]

theorem spin_core {z : CPhase} (a : TwoTorus) : spin a z ∈ core ↔ z ∈ core := by simp [core]

@[fun_prop] theorem spin_cont : Continuous (fun u : TwoTorus × CPhase => spin u.1 u.2) :=
  continuous_snd.mul (phaseExp_cont.comp continuous_fst)

def rotations (a : TwoTorus) : CPhase ≃ₜ CPhase :=
  ⟨⟨spin a,spin (-a),spin_cancel a,fun z => by rw [← spin_add,add_neg_cancel,spin_zero]⟩,
    continuous_id.mul continuous_const,continuous_id.mul continuous_const⟩

theorem spin_isometry (a : TwoTorus) : Isometry (spin a) := by
  apply Isometry.of_dist_eq
  intro z w
  rw [dist_eq_norm,dist_eq_norm,spin,spin,← sub_mul]
  have hn (i : Digit) : ‖phaseExp a i‖₊ = 1 := by
    apply NNReal.eq
    exact phaseExp_mem a i
  simp [Pi.norm_def,hn]

end K3HermanRings
end
