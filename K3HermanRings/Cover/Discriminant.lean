module

public import K3HermanRings.Cover.Determinant
public import K3HermanRings.Cover.Deck
import Mathlib.Tactic

/-!
# The branch discriminant

The discriminant of the binary resultant is independent of the chosen
frames up to a square. At a zero it equals the square of the vertical
Jacobian in the two moving factors, with the corresponding weight.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Cover

open Projective Model Penteract

def delta (F : System) (x u : Vec) :=
  polar F x u ^ 2 - 4 * quad F x * quad F u

def disc (F : System) := delta F (basis 0) (basis 1)

variable {F : System} {x u z v : Vec} {w m : VPair}

theorem Bilinear.plus (h : Bilinear F) (x u : Vec) :
    quad F (x + u) = quad F x + polar F x u + quad F u := by
  simpa using h.quad_expand x u 1 1

theorem Bilinear.coord (h : Bilinear F) (x : Vec) :
    quad F x = x 0 ^ 2 * quad F (basis 0) +
      x 0 * x 1 * polar F (basis 0) (basis 1) + x 1 ^ 2 * quad F (basis 1) :=
  (congrArg (quad F) (expand_basis x)).trans (h.quad_expand _ _ _ _)

theorem Bilinear.delta (h : Bilinear F) (x u : Vec) :
    delta F x u = det x u ^ 2 * disc F := by
  have he : polar F x u = quad F (x+u) - quad F x - quad F u := by
    rw [h.plus]; ring
  unfold Cover.delta disc
  rw [he,h.coord (x+u),h.coord x,h.coord u]
  simp only [Pi.add_apply,det,Cover.delta]
  ring

theorem Bilinear.polar (h : Bilinear F) (x u z v : Vec) :
    det z v * polar F x u = det (F x z) (F u v) + det (F u z) (F x v) := by
  have hh := h.minor ((1:ℂ) • x + (1:ℂ) • u) z v
  rw [h.left,h.left] at hh
  simp only [one_smul,h.plus,det_add_left,det_add_right,h.minor] at hh
  linear_combination -hh

theorem Bilinear.disc_jac (h : Bilinear F) (he : Cut F w) (m : VPair) :
    (det (w 0) (m 0) * det (w 1) (m 1))^2 * disc F = jac F w m ^ 2 := by
  rw [mul_pow,mul_right_comm,mul_comm,← h.delta]
  have hp := h.polar (w 0) (m 0) (w 1) (m 1)
  have hq := (h.minor (w 0) (w 1) (m 1)).symm
  simp only [show F _ _ = 0 from he,det_zero_left,zero_add] at hp hq
  unfold Cover.delta jac dx dz
  rw [← hp]
  linear_combination -4 * det (w 1) (m 1) * quad F (m 0) * hq

theorem Proper.fixed_disc (h : Proper F) (hw : Valid w) (he : Cut F w) :
    exchange (Fiber F) (proj w) = proj w ↔ disc F = 0 := by
  obtain ⟨m,hm⟩ := transversal hw
  have hn : det (w 0) (m 0) * det (w 1) (m 1) ≠ 0 := mul_ne_zero (hm 0) (hm 1)
  rw [h.fixed_iff hw he hm,← sq_eq_zero_iff,← h.toBilinear.disc_jac he,
    mul_eq_zero,or_iff_right (pow_ne_zero 2 hn)]

theorem deck_fixed {s : Param} (h : Good s) {y : VPair} (hy : Valid y)
    {p : Surface s} (hp : p.val.2 = proj y) :
    Deck.A h p = p ↔ disc (pencil s y) = 0 := by
  have he : (p.val.1,proj y) ∈ locus s := by rw [← hp]; exact p.property
  have hf := (projection_iff _ hy).mp he
  have hh := (pencil_proper h hy).fixed_disc (valid_rep p.val.1) hf
  rw [proj_rep] at hh
  rw [Subtype.ext_iff,Prod.ext_iff,and_iff_left (Deck.A_fixes h p)]
  change exchange (above s p.val.2) p.val.1 = p.val.1 ↔ _
  rw [hp,above_eq s hy]
  exact hh

end K3HermanRings.Cover
end
