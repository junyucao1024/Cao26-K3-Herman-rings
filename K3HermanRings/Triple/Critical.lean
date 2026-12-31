module

public import K3HermanRings.Triple.Smooth
import Mathlib.Tactic

/-! # A critical tensor forces loss of rank on the original surface -/

@[expose] public noncomputable section

namespace K3HermanRings.Triple

open Projective Model Penteract Cover Geometry Set Filter Metric
open scoped Topology Real

variable {s : Param}

open Function

def pair (e v : Vec) := v 0 * e 0 + v 1 * e 1

theorem detects {L : Four →L[ℂ] Vec} (h : Surjective L) (e : Vec)
    (ha : pair e (L (basis 0,0)) = 0) (hb : pair e (L (basis 1,0)) = 0)
    (hc : pair e (L (0,basis 0)) = 0) (hd : pair e (L (0,basis 1)) = 0) :
    e = 0 := by
  have ha' (u v : Vec) : pair e (u+v) = pair e u + pair e v := by simp [pair]; ring
  have hb' (a : ℂ) (v : Vec) : pair e (a • v) = a * pair e v := by simp [pair]; ring
  funext i
  obtain ⟨⟨x,y⟩,he⟩ := h (basis i)
  have hj : (x,y) = x 0 • (basis 0,(0:Vec)) + x 1 • (basis 1,(0:Vec)) +
      y 0 • ((0:Vec),basis 0) + y 1 • ((0:Vec),basis 1) := by
    ext k <;> simp [← expand_basis]
  have hi : pair e (basis i) = 0 := by
    rw [← he,hj]
    simp only [map_add,map_smul,ha',hb',ha,hb,hc,hd,mul_zero,zero_add]
  fin_cases i <;> simpa [pair] using hi

theorem eval (s : Param) (u : Five ℂ) :
    pair (u 4) (eqns s ![u 0,u 2] ![u 1,u 3]) = contract (baseChange s) u := by
  have h : ![u 0,u 1,u 2,u 3,u 4] = u := by funext i; fin_cases i <;> rfl
  exact (form_coordinates _ (u 0) (u 1) (u 2) (u 3) (u 4)).symm.trans (by rw [form,h])

def based (u : VPair) (h : Valid u) : PairFrame :=
  ⟨u,(transversal h).choose,(transversal h).choose_spec⟩

def atTuple (u : Five ℂ) (hu : Penteract.Proper u) : Frame :=
  ⟨based ![u 0,u 2] (Fin.forall_fin_two.mpr ⟨hu 0,hu 2⟩),
   based ![u 1,u 3] (Fin.forall_fin_two.mpr ⟨hu 1,hu 3⟩)⟩

theorem no_critical (h : SmoothFour s) : ¬ Critical (baseChange s) := by
  rintro ⟨u,hu,hc⟩
  let F := atTuple u hu
  have he : F.sectionAt s 0 = 0 := by
    simp only [Frame.sectionAt,Prod.fst_zero,Prod.snd_zero,PairFrame.lift_zero]
    funext i
    have he : update u 4 (basis i) = ![u 0,u 1,u 2,u 3,basis i] := by
      funext j; fin_cases j <;> rfl
    have h' := hc 4 (basis i)
    rw [he] at h'
    exact h'
  have hz (i : Slot) (a : Vec) := (eval s (update u i a)).trans (hc i a)
  apply hu 4
  refine detects (h F he) _ ?_ ?_ ?_ ?_
  · rw [F.first,dx,Cover.pencil]
    simp only [Prod.fst_zero,Prod.snd_zero,PairFrame.lift_zero]
    exact hz 0 (F.one.m 0)
  · rw [F.second,dz,Cover.pencil]
    simp only [Prod.fst_zero,Prod.snd_zero,PairFrame.lift_zero]
    exact hz 2 (F.one.m 1)
  · rw [F.third,dx,Cover.pencil,transpose_eqns]
    simp only [Prod.fst_zero,Prod.snd_zero,PairFrame.lift_zero]
    exact hz 1 (F.two.m 0)
  · rw [F.fourth,dz,Cover.pencil,transpose_eqns]
    simp only [Prod.fst_zero,Prod.snd_zero,PairFrame.lift_zero]
    exact hz 3 (F.two.m 1)

end K3HermanRings.Triple
end
