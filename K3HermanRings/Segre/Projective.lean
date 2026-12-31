module

public import K3HermanRings.Segre.Image
import Mathlib.Tactic

/-! # Projective embedding and inverse in affine coordinates -/

@[expose] public noncomputable section

namespace K3HermanRings.Segre

open Projective Geometry Cover Model Penteract Deck Intersection Set Filter
open scoped Topology

variable {s : Param} {p : Surface s}

open Topology

def assemble (x y : VPair) : Axis → Vec := ![x 0,y 0,x 1,y 1]

theorem basic {x y : VPair} (hx : Valid x) (hy : Valid y) :
    ∀ i, assemble x y i ≠ 0 := by
  intro i
  fin_cases i
  · exact hx 0
  · exact hy 0
  · exact hx 1
  · exact hy 1

theorem unassemble (x y : VPair) : project (assemble x y) = (proj x,proj y) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> rfl

theorem embed_cont : Continuous embed := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨f,g,hf,hg,he⟩ := local_reps p
  let v := fun q => assemble (f q) (g q)
  let good := fun q => Valid (f q) ∧ Valid (g q)
  let w := fun q => if good q then v q else lift q
  have hw (q : Ambient) : ∀ i, w q i ≠ 0 := by
    by_cases h : good q
    · rw [show w q = v q from ite_eq_left h]
      exact basic h.1 h.2
    rw [show w q = lift q from ite_eq_right h]
    exact lift_ne _
  have hc : ContinuousAt v p := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · exact continuousAt_pi.mp hf 0
    · exact continuousAt_pi.mp hg 0
    · exact continuousAt_pi.mp hf 1
    · exact continuousAt_pi.mp hg 1
  have hc' : ContinuousAt w p := hc.congr (he.mono fun q h =>
    (ite_eq_left (show good q from ⟨h.1,h.2.1⟩)).symm)
  have ht : Continuous (pure : (Axis → Vec) → Tensor) := by unfold pure; fun_prop
  have hh : ContinuousAt (fun q => (⟨pure (w q),pure_ne (hw q)⟩ : {z : Tensor // z ≠ 0})) p :=
    tendsto_subtype_rng.mpr (ht.continuousAt.comp hc')
  apply (Projectivization.continuous_mk' (K := ℂ)).continuousAt.comp hh |>.congr
  filter_upwards [he] with q hq
  refine (via_factors (hw q) ?_).symm
  intro i
  rw [show w q = v q from ite_eq_left (show good q from ⟨hq.1,hq.2.1⟩),
    project_eq,show project (v q) = q from (unassemble _ _).trans hq.2.2]

theorem closed_embedding (s : Param) : IsClosedEmbedding (embedding (s := s)) :=
  (embed_cont.comp continuous_subtypeVal).isClosedEmbedding
    (embed_injective.comp Subtype.val_injective)

theorem ratio (p : Surface s) (a : Index) (ha : (embedding p).rep a ≠ 0) (i : Axis) :
    affine (a i) (factors p.val i) =
      (embedding p).rep (Function.update a i (a i+1)) / (embedding p).rep a := by
  rw [affine_eq (recover_factors (a := a) (z := (embedding p).rep) ha i)
    (recover_point ha i),slice,slice,Function.update_eq_self]

end K3HermanRings.Segre
end
