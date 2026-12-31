module

public import K3HermanRings.Segre.Embed
import Mathlib.Tactic

/-! # The surface as a projective linear section of the Segre variety -/

@[expose] public noncomputable section

namespace K3HermanRings.Segre

open Projective Geometry Cover Model Penteract Deck Intersection Set Filter
open scoped Topology

variable {s : Param} {p : Surface s}

open Topology

def project (v : Axis → Vec) : Ambient :=
  (proj ![v 0,v 2],proj ![v 1,v 3])

theorem project_eq (v : Axis → Vec) (i : Axis) : point (v i) = factors (project v) i := by
  fin_cases i <;> rfl

theorem project_lift (q : Ambient) : project (lift q) = q :=
  factors_ext (funext fun i => by rw [← project_eq]; exact point_rep _)

def linear (s : Param) (z : Tensor) : Vec := fun i =>
  ∑ k : Word, (s k : ℂ) * (z ![k 0,k 1,k 2,k 3] * basis i (k 4))

theorem linear_smul (s : Param) (z : Tensor) (c : ℂ) : linear s (c • z) = c • linear s z := by
  funext i
  simp only [linear,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem linear_apply (s : Param) (v : Axis → Vec) :
    linear s (pure v) = eqns s ![v 0,v 2] ![v 1,v 3] := by
  funext i
  simp [linear,eqns_formula,pure,Fin.prod_univ_four]

theorem linear_iff (s : Param) {v : Axis → Vec} (hv : ∀ i, v i ≠ 0) :
    linear s (pure v) = 0 ↔ project v ∈ locus s := by
  have h₁ : Valid ![v 0,v 2] := Fin.forall_fin_two.mpr ⟨hv 0,hv 2⟩
  have h₂ : Valid ![v 1,v 3] := Fin.forall_fin_two.mpr ⟨hv 1,hv 3⟩
  rw [linear_apply,project,locus_iff _ h₁ h₂]

def embedding (p : Surface s) := embed p.val

theorem image (s : Param) :
    range (embedding (s := s)) = {z : P15 | minors z.rep ∧ linear s z.rep = 0} := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨c,hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ _ (pure_ne (lift_ne p.val))
    change (c : ℂ) • pure (lift p.val) = (embedding p).rep at hc
    have he : linear s (pure (lift p.val)) = 0 :=
      (linear_iff s (lift_ne p.val)).mpr (by rw [project_lift]; exact p.property)
    exact ⟨hc ▸ homogeneous (pure_minors _) c,by rw [← hc,linear_smul,he,smul_zero]⟩
  rintro ⟨hm,he⟩
  obtain ⟨a,ha⟩ := Function.ne_iff.mp z.rep_ne_zero
  have hv := recover_factors (a := a) (z := z.rep) ha
  have hx := reconstruct hm (a := a) ha
  have ht := (linear_iff s hv).mp (by rw [hx,linear_smul,he,smul_zero])
  refine ⟨⟨_,ht⟩,?_⟩
  change embed (project _) = _
  rw [via_factors hv (project_eq _)]
  exact ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ z.rep_ne_zero).mpr ⟨_,hx.symm⟩).trans
    (Projectivization.mk_rep z)

end K3HermanRings.Segre
end
