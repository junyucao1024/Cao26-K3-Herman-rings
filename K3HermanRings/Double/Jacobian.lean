module

public import K3HermanRings.Residue.Sign
import Mathlib.Tactic

/-!
# The square-root coordinate

On the double cover retain the sign of the vertical determinant.
The residue formula makes the definition independent of the
coordinates and of both representatives in the moving factors.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Double

open Projective Geometry Residue Cover Model Penteract Deck

variable {s : Param} {p : Surface s} {v : VPair}

def frame (q : PPair) : PairFrame :=
  ⟨rep q,Classical.choose (transversal (valid_rep q)),
    Classical.choose_spec (transversal (valid_rep q))⟩

@[simp] theorem frame_repr (q : PPair) : proj (frame q).x = q := proj_rep q

def rootWith (s : Param) (X : PairFrame) (v : VPair) :=
  jac (pencil s v) X.x X.m / X.wt

def root (p : Surface s) (v : VPair) := rootWith s (frame p.val.1) v

theorem weight (p : Surface s) (v : VPair) (a : Vec) :
    root p (fun i => a i • v i) = (a 0 * a 1)^2 * root p v := by
  have he (x z : Vec) :
      pencil s (fun i => a i • v i) x z = (a 0 * a 1) • pencil s v x z := by
    simpa [pencil] using eqns_scale s ![x,z] v 1 a
  simp only [root,rootWith,jac,dx,dz,he,det_smul_left,det_smul_right]
  ring

theorem square (hv : Valid v) (hp : p.val.2 = proj v) :
    root p v ^ 2 = branchValue s v := by
  have he : Cut (pencil s v) (frame p.val.1).x :=
    (projection_iff _ hv).mp (by rw [← hp]; exact p.property)
  rw [root,rootWith,div_pow,← (pencil_bilinear s v).disc_jac he]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 2 (frame p.val.1).wt_ne)

theorem value (h : Good s) (hv : Valid v) (hp : p.val.2 = proj v)
    {X : PairFrame} (hx : proj X.x = p.val.1) :
    root p v = rootWith s X v := by
  obtain ⟨U,j,u,hu,hj,rfl⟩ := atlas h p
  obtain ⟨m,hm⟩ := transversal hv
  let Y : PairFrame := ⟨v,m,hm⟩
  have aux (Z : PairFrame) (hz : proj Z.x = (j u).val.1) :
      omega j u * rootWith s Z v =
        Y.wt * (fderiv ℂ (baseComponent Y ∘ j) u).det * flip.det := by
    have he : (Frame.mk Z Y).param 0 = (j u).val := by
      simpa [Frame.param,Frame.lift,project] using Prod.ext hz hp.symm
    rw [rootWith,← mul_div_assoc,div_eq_iff Z.wt_ne]
    change omega j u * jac (pencil s Y.x) Z.x Z.m = _
    rw [← vertical_jac s (Frame.mk Z Y),← mul_assoc,vertical_formula h (hj.analytic _ hu) he]
    ring
  exact mul_left_cancel₀ (nonvanishing h hj hu) ((aux _ (frame_repr _)).trans (aux X hx).symm)

theorem sign (h : Good s) (hv : Valid v) (hp : p.val.2 = proj v) :
    root (A h p) v = -root p v := by
  by_cases he : A h p = p
  · have hz := (deck_fixed h hv hp).mp he
    rw [he,sq_eq_zero_iff.mp ((square hv hp).trans hz),neg_zero]
  obtain ⟨X,Y,h₁,h₂⟩ := orbit_frames h he
  have h₁' : proj X.x = p.val.1 := by
    simpa [Frame.param,Frame.lift,project] using congrArg Prod.fst h₁
  have h₂' : proj (opposite X).x = (A h p).val.1 := by
    simpa [Frame.param,Frame.lift,project] using congrArg Prod.fst h₂
  rw [value h hv ((A_fixes h p).trans hp) h₂',value h hv hp h₁',
    rootWith,rootWith,opposite_weight,← neg_div]
  exact congrArg (· / X.wt) (det_swap _ _)

theorem unique (h : Good s) (hv : Valid v) (hp : p.val.2 = proj v)
    {q : Surface s} (hq : q.val.2 = proj v) (he : root q v = root p v) : q = p := by
  by_contra hn
  have ht := A_flips h (hp.trans hq.symm) (Ne.symm hn)
  rw [← ht,sign h hv hp] at he
  have hz := (deck_fixed h hv hp).mpr (by
    change branchValue s v = 0
    rw [← square hv hp,show root p v = 0 by linear_combination -he / 2]
    norm_num)
  exact hn (ht.symm.trans hz)

theorem onto (h : Good s) (hv : Valid v) {z : ℂ} (hz : z ^ 2 = branchValue s v) :
    ∃ p : Surface s, p.val.2 = proj v ∧ root p v = z := by
  obtain ⟨p,hp⟩ := projection_surjective s (proj v)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((square hv hp).trans hz.symm) with he|he
  · exact ⟨p,hp,he⟩
  exact ⟨A h p,hp,by rw [sign h hv hp,he,neg_neg]⟩

end K3HermanRings.Double
end
