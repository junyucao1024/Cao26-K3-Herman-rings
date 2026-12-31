module

public import K3HermanRings.Graph.System
public import K3HermanRings.Phase.Wind
import Mathlib.Tactic

/-! # Central roots and independent changes of angle lifts -/

public noncomputable section

namespace K3HermanRings.Graph

open Model

theorem circleExp_one (x : ℂ) : circleExp x = 1 ↔ sn x = 0 := by
  simpa using (sn_sub_zero x 0).symm

theorem split_coord {a : Phase} (ha : a ∈ window) (i : Digit) :
    circleExp (cpx a i) ≠ 1 := fun h => sn_ne ha i ((circleExp_one _).mp h)

theorem central_distinct {a : Phase} (ha : a ∈ window) :
    wind 0 ≠ wind (cpx a) := by
  rw [wind_zero]
  exact fun h => split_coord ha 0 (congrFun h.symm 0)

theorem central_roots {a : Phase} (ha : a ∈ window) (d : CPhase) :
    products (cpx a) d = 0 ↔ wind d = wind 0 ∨ wind d = wind (cpx a) := by
  have h₀ := split_coord ha 0
  have h₁ := split_coord ha 1
  simp only [funext_iff,Fin.forall_fin_two,products,Matrix.cons_val_zero,Matrix.cons_val_one,
    Pi.zero_apply,mul_eq_zero,sn_sub_zero,wind,circleExp_zero]
  simp only [← circleExp_one]
  grind

theorem cs_int_ne (k : ℤ) : cs k ≠ 0 := by
  intro h
  have hh := cs_int_sq k
  simp [h] at hh

theorem angles_turn (t : Param) (x y : CPhase) (h k : Mode) :
    angles t (x + turn h) (y + turn k) = 0 ↔ angles t x y = 0 := by
  simp only [angles,turn,Pi.add_apply,cayley_shift,equations_scale,smul_eq_zero,
    mul_eq_zero,cs_int_ne,false_or]

variable (v : Param) (side : Side)

theorem system_turn {p : Params} (hp : p.2 ∈ window) (z d : CPhase) (k : Mode) :
    system v side ((extend p,z),d + turn k) = 0 ↔ system v side ((extend p,z),d) = 0 := by
  rw [system_iff v side hp,system_iff v side hp]
  have hz : turn 0 = 0 := by ext; simp [turn]
  cases side
  · have he := angles_turn (smooth v p) z (z-d) 0 (-k)
    simpa only [hz,first,second,sub_add_eq_sub_sub,turn_neg,add_zero, ← sub_eq_add_neg] using he
  · simpa [hz,first,second,add_assoc] using angles_turn (smooth v p) (z+d) z k 0

theorem system_wind {p : Params} (hp : p.2 ∈ window) {z d d' : CPhase}
    (he : wind d = wind d') :
    system v side ((extend p,z),d) = 0 ↔ system v side ((extend p,z),d') = 0 := by
  obtain ⟨k,rfl⟩ := (wind_eq _ _).mp he
  exact system_turn v side hp _ _ _

end K3HermanRings.Graph
end
