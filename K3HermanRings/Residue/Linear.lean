module

public import K3HermanRings.Residue.Determinants
import Mathlib.Tactic

/-!
# Linear residue

J is the derivative of the equations, D is a pair of tangent vectors
and m is the oriented density of the ambient chart. The value on D
is characterized by all choices of the two supplementary rows L.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Residue

open Geometry

def HasValue (J : Row) (D : Column) (m w : ℂ) : Prop :=
  ∀ L : Row, w * (L.prod J).det = m * (L.comp D).det

variable {J J' L : Row} {D D' : Column} {m m' w w' : ℂ}

theorem exists_value (h : Function.Surjective J) (hD : ∀ v, J (D v) = 0) (m : ℂ) :
    ∃ w, HasValue J D m w := by
  obtain ⟨R,hR⟩ := right_inverse h
  refine ⟨m * (D.coprod R).det,fun L => ?_⟩
  have he := det_upper ((L.prod J).comp (D.coprod R)) (L.comp D) (ContinuousLinearMap.id ℂ Vec)
    (fun v => by change L (D v + R 0) = L (D v); rw [map_zero,add_zero])
    (fun v => by change J (D v + R 0) = 0; rw [map_zero,add_zero,hD])
    (fun v => by change J (D 0 + R v) = v; rw [map_zero,zero_add,hR])
  rw [det_comp,det_id,mul_one] at he
  rw [mul_assoc,mul_comm (D.coprod R).det,he]

theorem HasValue.unique (h : Function.Surjective J) (v : HasValue J D m w)
    (v' : HasValue J D m w') : w = w' := by
  obtain ⟨L,hL⟩ := supplement h
  exact mul_right_cancel₀ ((regular_iff _).mp hL) ((v L).trans (v' L).symm)

theorem HasValue.ne (h : Function.Surjective J) (hD : ∀ v, J (D v) = 0)
    (hi : Function.Injective D) (hm : m ≠ 0) (hw : HasValue J D m w) : w ≠ 0 := by
  obtain ⟨L,hL⟩ := supplement h
  have he : (L.comp D).IsInvertible := by
    apply invertible
    intro v hv
    apply hi
    apply hL.injective
    rw [map_zero,map_zero]
    exact Prod.ext hv (hD v)
  exact left_ne_zero_of_mul ((hw L).symm ▸ mul_ne_zero hm ((regular_iff _).mp he))

theorem HasValue.reparam (hw : HasValue J D m w) (K : EndV) :
    HasValue J (D.comp K) m (w * K.det) := by
  intro L
  have he : L.comp (D.comp K) = (L.comp D).comp K := rfl
  rw [he,det_comp,← mul_assoc,← hw L]
  ring

theorem scale_normal (J L : Row) (c : ℂ) :
    (L.prod (c • J)).det = c^2 * (L.prod J).det := by
  let M : EndW := π₁.prod (c • π₂)
  have h : L.prod (c • J) = M.comp (L.prod J) := rfl
  have he := det_upper M (ContinuousLinearMap.id ℂ Vec) (c • ContinuousLinearMap.id ℂ Vec)
    (fun _ => rfl) (fun _ => (smul_zero c : c • (0 : Vec) = 0)) (fun _ => rfl)
  rw [h,det_comp,he,det_id,one_mul,det_scalar]

theorem HasValue.transport (hw : HasValue J D m w) {H : EndW} {c : ℂ}
    (he : J'.comp H = c • J) (hd : D' = H.comp D) (hm : m' * H.det = c^2 * m)
    (hn : H.det ≠ 0) : HasValue J' D' m' w := by
  intro L
  have h : (L.prod J').comp H = (L.comp H).prod (c • J) := by rw [← he]; rfl
  have hd' : L.comp D' = (L.comp H).comp D := by rw [hd]; rfl
  apply mul_right_cancel₀ hn
  rw [hd',mul_assoc,← det_comp,h,scale_normal]
  linear_combination c^2 * hw (L.comp H) - ((L.comp H).comp D).det * hm

end K3HermanRings.Residue
end
