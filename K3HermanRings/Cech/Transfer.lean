module

public import K3HermanRings.Cech.Operations
import Mathlib.Tactic

/-! # Pullback of relative opens and regular functions -/

@[expose] public noncomputable section

namespace K3HermanRings.Cech.Affine

open MvPolynomial Set

variable {M σ : Type} {A : Affine M σ} {U V : Set M} {f g : M → ℂ}

variable {τ : Type} {B : Affine M τ}

/-- Every open subset cuts out a relatively open set on the source chart. -/
theorem transfer_open (ho : A.Open B.carrier)
    (ht : ∀ i, A.Reg (fun x => B.coord x i) B.carrier) (hu : B.Open U) :
    A.Open (U ∩ B.carrier) := by
  intro x hx hm
  obtain ⟨p,hp,hs⟩ := hu x hm.2 hm.1
  have hh : A.Open (B.D p) := (Reg.comp _ ht p).nonzero ho
  obtain ⟨q,hq,hq'⟩ := hh x hx hp
  exact ⟨q,hq,fun _ h => ⟨hs (hq' h),(hq' h).1⟩⟩

theorem transfer (ho : A.Open B.carrier)
    (ht : ∀ i, A.Reg (fun x => B.coord x i) B.carrier) (hr : B.Reg f U) :
    A.Reg f (U ∩ B.carrier) := by
  apply Reg.local
  intro x hx hm
  obtain ⟨p,q,hq,he⟩ := hr x hm.2 hm.1
  have hr' (r : Poly τ) : A.Reg (fun y => B.ev y r) B.carrier := Reg.comp _ ht r
  refine ⟨B.D q,(hr' q).nonzero ho,⟨hm.2,hq⟩,?_⟩
  have hs : (U ∩ B.carrier) ∩ B.D q ⊆ B.carrier := fun _ h => h.1.2
  exact (((hr' p).mono hs).div ((hr' q).mono hs) (fun _ _ h => h.2.2)).congr
    fun y _ hy => (div_eq_iff hy.2.2).mpr (he y hy.2 hy.1.1).symm

theorem Open.rel (ho : A.Open (U ∩ A.carrier)) : A.Open U := by
  intro x hx hu
  obtain ⟨p,hp,hs⟩ := ho x hx ⟨hu,hx⟩
  exact ⟨p,hp,hs.trans inter_subset_left⟩

theorem Reg.rel (hr : A.Reg f (U ∩ A.carrier)) : A.Reg f U := by
  intro x hx hu
  obtain ⟨p,q,hq,he⟩ := hr x hx ⟨hu,hx⟩
  exact ⟨p,q,hq,fun y hy hy' => he y hy ⟨hy',hy.1⟩⟩

end K3HermanRings.Cech.Affine
end
