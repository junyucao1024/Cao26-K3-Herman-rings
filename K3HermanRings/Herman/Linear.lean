module

public import K3HermanRings.Herman.Frame
public import K3HermanRings.Strip.Symmetry
import Mathlib.Tactic

/-!
# Linear correction in the derivative frame

The mean equation fixes a translation. The small-divisor equation
determines a vector field. Conjugation and averaging restore reality
without increasing either estimate.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Herman

variable {r γ δ e : ℝ} {a : Phase} {u E v : Field2} {t : CPhase}

def frame (u : Field2) (z : CPhase) : End2 := 1 + fderiv ℂ u z

theorem frame_apply (u : Field2) (z w : CPhase) :
    frame u z w = w + fderiv ℂ u z w := rfl

theorem frame_regular (hu : Regular r u) : Regular r (frame u) :=
  (regular_const r 1).add hu.deriv

theorem frame_symm (hu : Regular r u) (hm : RealOnStrip r u) {z : CPhase}
    (hz : z ∈ Strip r) (w : CPhase) :
    frame u (star z) (star w) = star (frame u z w) := by
  rw [frame_apply, frame_apply, hm.deriv hu.hol hz, star_add]

theorem frame_bound (hn : Bound r (fderiv ℂ u) (1/8)) : Bound r (frame u) 2 := by
  intro z hz
  unfold frame
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  linarith [hn z hz]

def LinearEq (r : ℝ) (a : Phase) (u E v : Field2) (t : CPhase) : Prop :=
  ∀ z ∈ Strip r, frame u (z + cpx a) (v (z + cpx a) - v z) = E z - t

theorem LinearEq.real (h : LinearEq r a u E v t) (hu : Regular r u) (hm : RealOnStrip r u)
    (hE : RealOnStrip r E) :
    LinearEq r a u E (symmPart v) ((2 : ℂ)⁻¹ • (t + star t)) := by
  intro z hz
  have hh := h (star z) (strip_star hz)
  have he : frame u (z + cpx a) (star (v (star (z + cpx a))) - star (v (star z))) =
      E z - star t := by
    rw [← star_sub]
    have hfr := frame_symm hu hm (strip_star (strip_rot hz a))
      (v (star (z + cpx a)) - v (star z))
    rw [star_star, star_add, star_cpx, hh, hE z hz, star_sub, star_sub, star_star] at hfr
    rw [star_add, star_cpx, star_sub]
    exact hfr
  unfold symmPart
  rw [← smul_sub, add_sub_add_comm, map_smul, map_add, h z hz, he,
    sub_add_sub_comm, smul_sub, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

/-- The estimates are uniform over the whole smaller strip. -/
theorem solve_linear (ha : DC γ a) (hg : 0 < γ) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hδ : 2 * δ < r) (hu : Regular r u) (hm : RealOnStrip r u)
    (hn : Bound r (fderiv ℂ u) (1/8)) (hE : Regular r E) (he : RealOnStrip r E)
    (hb : Bound r E e) :
    ∃ t : CPhase, star t = t ∧ ‖t‖ ≤ 4 * e ∧ ∃ v : Field2,
      Regular (r - 2 * δ) v ∧ RealOnStrip (r - 2 * δ) v ∧
      Bound (r - 2 * δ) v (loss γ * (10 * e) / δ ^ 5) ∧ LinearEq (r - 2 * δ) a u E v t := by
  let M := fun z => frame u (z + cpx a)
  have hr : 0 < r := by linarith
  have hM : Regular r M := (frame_regular hu).translate a
  have hN : ∀ z ∈ Strip r, ‖M z - 1‖ ≤ 1/8 := by
    intro z hz
    simpa only [M, frame, add_sub_cancel_left] using hn _ (strip_rot hz a)
  obtain ⟨t,ht,w,hw,hw',hzero,heq⟩ := mean_equation hr hM hN hE hb
  obtain ⟨v,hv,hv',hv''⟩ := cohomology ha hg hw hw' hzero hd hd1 hδ
  have hs : r - 2 * δ ≤ r := by linarith
  have hlin : LinearEq (r - 2 * δ) a u E v t := by
    intro z hz
    rw [hv'' z hz]
    exact heq z (strip_mono hs hz)
  refine ⟨(2 : ℂ)⁻¹ • (t + star t), ?_, norm_half_sum ht ht, symmPart v,
    hv.symmPart, symmPart_real _ _, hv'.symmPart, hlin.real (hu.mono hs) (hm.mono hs) (he.mono hs)⟩
  simp [star_smul, add_comm]

def change (u v : Field2) (z : CPhase) : CPhase := frame u z (v z)

theorem change_regular (hu : Regular r u) (hv : Regular r v) : Regular r (change u v) :=
  regular_apply (frame_regular hu) hv

theorem change_real (hu : Regular r u) (hm : RealOnStrip r u) (hv : RealOnStrip r v) :
    RealOnStrip r (change u v) := by
  intro z hz
  rw [change, hv _ hz, frame_symm hu hm hz]
  rfl

end K3HermanRings.Herman
end
