module

public import K3HermanRings.Graph.Section
public import K3HermanRings.Model.Jacobian
import Mathlib.Tactic

/-!
# The two projection systems

The unknown is always the difference (x,z) minus (y,w). Its sign is
unchanged when the projection is switched.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Graph

open Model

inductive Side
  | xz
  | yw

def first (side : Side) (z d : CPhase) : CPhase :=
  match side with
  | .xz => z
  | .yw => z + d

def second (side : Side) (z d : CPhase) : CPhase :=
  match side with
  | .xz => z - d
  | .yw => z

theorem difference (side : Side) (z d : CPhase) : first side z d - second side z d = d := by
  cases side <;> simp [first,second]

def system (v : Param) (side : Side) : System := fun w =>
  deformed v w.1.1.1 w.1.1.2 (first side w.1.2 w.2) (second side w.1.2 w.2)

variable (v : Param) (side : Side)

theorem system_diff : Differentiable ℂ (system v side) := by
  have h₁ : Differentiable ℂ (fun w : InputSpace × CPhase => first side w.1.2 w.2) := by
    cases side <;> simp only [first] <;> fun_prop
  have h₂ : Differentiable ℂ (fun w : InputSpace × CPhase => second side w.1.2 w.2) := by
    cases side <;> simp only [second] <;> fun_prop
  exact diff_deformed v (show Differentiable ℂ (fun w : InputSpace × CPhase => w.1.1.1)
    by fun_prop) (show Differentiable ℂ (fun w : InputSpace × CPhase => w.1.1.2) by fun_prop) h₁ h₂

theorem system_periodic : Invariant (system v side) := by
  rintro k ⟨p,z⟩ d
  have h₁ : first side (z + turn k) d = first side z d + turn k := by
    cases side <;> simp [first, add_right_comm]
  have h₂ : second side (z + turn k) d = second side z d + turn k := by
    cases side <;> simp [second, sub_add_eq_add_sub]
  simp only [system,translate,deformed,difference,h₁,h₂,angles_shift,add_sub_add_right_eq_sub]

theorem weight_star (a : Phase) (z : CPhase) :
    weight (cpx a) (star z) = star (weight (cpx a) z) := by
  have h (i : Digit) : star (cs (cpx a i)) = cs (cpx a i) := by
    rw [← cs_star, show star (cpx a i) = cpx a i from congrFun (star_cpx a) i]
  rw [funext_iff, Fin.forall_fin_two]
  simp only [weight, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, star_mul, h,
    mul_comm, and_self]

theorem products_star (a : Phase) (d : CPhase) :
    products (cpx a) (star d) = star (products (cpx a) d) := by
  have h (i : Digit) : star (d i) - cpx a i = star (d i - cpx a i) := by simp [cpx]
  rw [funext_iff, Fin.forall_fin_two]
  simp only [products, Matrix.cons_val_zero,Matrix.cons_val_one,h,Pi.star_apply,
    sn_star,star_mul,mul_comm,and_self]

theorem system_compatible : Compatible (system v side) := by
  rintro ⟨l,b⟩ z d
  have h₁ : first side (star z) (star d) = star (first side z d) := by
    cases side <;> simp [first]
  have h₂ : second side (star z) (star d) = star (second side z d) := by
    cases side <;> simp [second]
  simp only [system,deformed,extend,difference,h₁,h₂,← star_sub,angles_star,weight_star,
    products_star,star_add,star_smul]
  simp

theorem system_center (a : Phase) (z d : CPhase) :
    system v side ((extend (0,a),z),d) = products (cpx a) d := by
  simp [system,deformed,extend,difference]

theorem system_simple {a : Phase} (ha : a ∈ window) {d : CPhase} (hd : d = 0 ∨ d = cpx a)
    (z : CPhase) : Simple (system v side) (extend (0,a),z) d := by
  constructor
  · exact (system_diff v side).differentiableOn.analyticOnNhd_of_finiteDimensional
      isOpen_univ _ (Set.mem_univ _)
  · rw [system_center]
    rcases hd with rfl|rfl <;> simp
  · rw [show (fun y => system v side ((extend (0,a),z),y)) = products (cpx a) from
      funext (system_center v side a z)]
    exact center_regular ha hd

theorem system_iff {p : Params} (hp : p.2 ∈ window) (z d : CPhase) :
    system v side ((extend p,z),d) = 0 ↔
      angles (smooth v p) (first side z d) (second side z d) = 0 :=
  deformed_iff hp v _ _ _

end K3HermanRings.Graph
end
