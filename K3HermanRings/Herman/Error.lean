module

public import K3HermanRings.Herman.Linear
public import KAM.Strip.Taylor
import Mathlib.Tactic

/-!
# Cancellation in one step of the normal form

Write the map as the target translation plus a periodic perturbation.
The derivative of its current conjugacy error accounts for the entire
linear defect left by the change of frame.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Herman

open Set KAM

variable {r R s : ℝ} {a : Phase} {p u v : Field2} {t b z : CPhase}

def liftMap (u : Field2) (z : CPhase) := z + u z

def error (a : Phase) (p u : Field2) (t : CPhase) (z : CPhase) :=
  u z + p (liftMap u z) - u (z + cpx a) - t

theorem liftMap_deriv (hu : Regular r u) (hz : z ∈ Strip r) :
    HasFDerivAt (liftMap u) (frame u z) z :=
  (hasFDerivAt_id (𝕜 := ℂ) z).add (hu.atPoint hz).hasFDerivAt

theorem comp_lift (hp : Regular R p) (hu : Regular r u)
    (hm : MapsTo (liftMap u) (Strip r) (Strip R)) :
    Regular r (p ∘ liftMap u) := by
  refine ⟨hp.hol.comp (differentiableOn_id.add hu.hol) hm, ?_⟩
  intro i z hz
  have hv : liftMap u (z + Pi.single i 1) = liftMap u z + Pi.single i 1 := by
    simp only [liftMap, hu.per i z hz, add_right_comm]
  rw [Function.comp_apply, hv, hp.per _ _ (hm hz)]
  rfl

theorem error_regular (a : Phase) (t : CPhase) (hp : Regular R p) (hu : Regular r u)
    (hm : MapsTo (liftMap u) (Strip r) (Strip R)) :
    Regular r (error a p u t) :=
  ((hu.add (comp_lift hp hu hm)).sub (hu.translate a)).sub (regular_const r t)

theorem error_real (a : Phase) (ht : star t = t) (hp : RealOnStrip R p)
    (hu : RealOnStrip r u) (hm : MapsTo (liftMap u) (Strip r) (Strip R)) :
    RealOnStrip r (error a p u t) := by
  intro z hz
  have he : liftMap u (star z) = star (liftMap u z) := by
    rw [liftMap, hu _ hz, liftMap, star_add]
  have hv : u (star z + cpx a) = star (u (z + cpx a)) := by
    rw [← hu _ (strip_rot hz a), star_add, star_cpx]
  simp only [error, he, hp _ (hm hz), hu z hz, hv, star_sub, star_add, ht]

theorem error_deriv (a : Phase) (t : CPhase) (hp : Regular R p) (hu : Regular r u)
    (hm : MapsTo (liftMap u) (Strip r) (Strip R)) (hz : z ∈ Strip r) (w : CPhase) :
    fderiv ℂ (error a p u t) z w =
      fderiv ℂ u z w + fderiv ℂ p (liftMap u z) (frame u z w) - fderiv ℂ u (z + cpx a) w := by
  have h₁ := (hp.atPoint (hm hz)).hasFDerivAt.comp z (liftMap_deriv hu hz)
  have h₂ := (hu.atPoint (strip_rot hz a)).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℂ) z).add_const (cpx a))
  have h₃ := (((hu.atPoint hz).hasFDerivAt.add h₁).sub h₂).sub_const t
  exact congrArg (fun L : End2 => L w) h₃.fderiv

/-- Exact identity before estimating either of the two quadratic terms. -/
theorem error_change (hp : Regular R p) (hu : Regular r u)
    (hm : MapsTo (liftMap u) (Strip r) (Strip R))
    (hl : LinearEq s a u (error a p u t) v b) (hz : z ∈ Strip r) (hz' : z ∈ Strip s) :
    error a p (u + change u v) (t + b) z =
      fderiv ℂ (error a p u t) z (v z) +
        (p (liftMap u z + change u v z) - p (liftMap u z) -
          fderiv ℂ p (liftMap u z) (change u v z)) := by
  have he := hl z hz'
  rw [map_sub, sub_eq_iff_eq_add] at he
  have ht : error a p u t z =
      frame u (z + cpx a) (v (z + cpx a)) - frame u (z + cpx a) (v z) + b := by
    rw [he]
    abel
  have hs : liftMap (u + change u v) z = liftMap u z + change u v z := by
    simp [liftMap, add_assoc]
  rw [error_deriv a t hp hu hm hz, error, hs]
  simp only [Pi.add_apply, change]
  have haux := congrArg (fun x => x + t - u z + u (z + cpx a)) ht
  rw [error] at haux
  have hsub : p (liftMap u z) =
      frame u (z + cpx a) (v (z + cpx a)) - frame u (z + cpx a) (v z) + b +
        t - u z + u (z + cpx a) := by rw [← haux]; abel
  rw [hsub]
  simp only [frame_apply]
  abel

end K3HermanRings.Herman
end
