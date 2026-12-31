module

public import K3HermanRings.Residue.Volume
public import K3HermanRings.Geometry.Ramification
import Mathlib.Tactic

/-!
# Vertical minor in a pair of exchanged frames

At a free orbit use the two points themselves as the origins and
points at infinity in the moving pair. The second frame exchanges
the two derivative columns and preserves the ambient weight.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Residue

open Geometry Projective Cover Model Penteract Deck

def flip : EndW := π₂.prod π₁

theorem flip_inv : flip.IsInvertible := by
  apply invertible
  intro v hv
  exact Prod.ext (congrArg Prod.snd hv) (congrArg Prod.fst hv)

theorem flip_ne : flip.det ≠ 0 := (regular_iff _).mp flip_inv

theorem vertical (J : Row) :
    (π₂.prod J).det * flip.det = det (J (basis 0,0)) (J (basis 1,0)) := by
  have he := det_lower ((π₂.prod J).comp flip) (ContinuousLinearMap.id ℂ Vec) (J.comp ι₁)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  rw [det_comp,det_id,one_mul,det_two] at he
  exact he

theorem vertical_jac (s : Param) (F : Frame) :
    (π₂.prod (F.J s 0)).det * flip.det = jac (pencil s F.two.x) F.one.x F.one.m := by
  rw [vertical,F.first,F.second]
  simp only [Prod.fst_zero,Prod.snd_zero,PairFrame.lift_zero,jac]

def opposite (G : PairFrame) : PairFrame :=
  ⟨G.m,G.x,fun i => by rw [det_swap]; exact neg_ne_zero.mpr (G.good i)⟩

theorem opposite_weight (G : PairFrame) : (opposite G).wt = G.wt := by
  simp only [PairFrame.wt,opposite]
  rw [det_swap (G.m 0),det_swap (G.m 1),neg_mul_neg]

theorem flip_vertical (s : Param) (X Y : PairFrame) :
    (π₂.prod ((Frame.mk (opposite X) Y).J s 0)).det =
      -(π₂.prod ((Frame.mk X Y).J s 0)).det := by
  apply mul_right_cancel₀ flip_ne
  rw [neg_mul,vertical_jac,vertical_jac]
  exact det_swap _ _

variable {s : Param} {j : CPhase → Surface s} {u : CPhase}

def baseComponent (Y : PairFrame) (p : Surface s) := Y.read p.val.2

theorem vertical_formula (h : Good s) (hj : HolAt j u) {X Y : PairFrame}
    (hp : (Frame.mk X Y).param 0 = (j u).val) :
    omega j u * (π₂.prod ((Frame.mk X Y).J s 0)).det =
      X.wt * Y.wt * (fderiv ℂ (baseComponent Y ∘ j) u).det := by
  let F := Frame.mk X Y
  have hf : F.sees (j u).val := hp ▸ F.sees_param 0
  have hr : F.readOn (j u) = 0 := by rw [Frame.readOn,← hp]; exact F.read_param _
  have hd : fderiv ℂ (baseComponent Y ∘ j) u = π₂.comp (tangent F j u) := by
    change fderiv ℂ (π₂ ∘ (F.readOn ∘ j)) u = _
    rw [fderiv_comp u π₂.differentiableAt (F.read_analytic hj hf).differentiableAt,π₂.fderiv]
    rfl
  have he := formula h hj hf π₂
  rw [hr] at he
  rw [hd]
  exact he

theorem jac_ne {p : Surface s} (h : Good s) (hp : A h p ≠ p)
    {X Y : PairFrame} (he : (Frame.mk X Y).param 0 = p.val) :
    (π₂.prod ((Frame.mk X Y).J s 0)).det ≠ 0 := by
  have hx : Valid X.x := by simpa using X.valid 0
  have hy : Valid Y.x := by simpa using Y.valid 0
  have hv : Represents (X.x,Y.x) p :=
    ⟨hx,hy,by simpa [Frame.param,Frame.lift] using he⟩
  have hn : disc (pencil s Y.x) ≠ 0 :=
    (deck_fixed h hy (congrArg Prod.snd hv.eq).symm).not.mp hp
  apply left_ne_zero_of_mul (b := flip.det)
  rw [vertical_jac]
  have hd := (pencil_bilinear s Y.x).disc_jac (w := X.x) hv.equations X.m
  have hu := mul_ne_zero (pow_ne_zero 2 X.wt_ne) hn
  exact fun hz => hu (hd.symm ▸ by rw [hz]; simp)

end K3HermanRings.Residue
end
