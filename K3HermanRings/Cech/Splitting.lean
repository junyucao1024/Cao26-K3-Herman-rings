module

public import K3HermanRings.Cech.Principal
import Mathlib.Tactic

/-! # Affine vanishing on arbitrary covers -/

@[expose] public noncomputable section

namespace K3HermanRings.Cech.Affine

open MvPolynomial Set

variable {M σ : Type} {A : Affine M σ}

variable [Finite σ] {ι : Type*} {U : ι → Set M} {F : ι → ι → M → ℂ}

theorem split_cover (ho : ∀ i, A.Open (U i)) (hc : ∀ x ∈ A.carrier, ∃ i, x ∈ U i)
    (hr : ∀ i j, A.Reg (F i j) (U i ∩ U j))
    (he : ∀ i j k x, x ∈ A.carrier → x ∈ U i → x ∈ U j → x ∈ U k →
      F i j x + F j k x = F i k x) :
    ∃ b : ι → M → ℂ, (∀ i, A.Reg (b i) (U i)) ∧
      ∀ i j x, x ∈ A.carrier → x ∈ U i → x ∈ U j → F i j x = b j x - b i x := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hi => exact ⟨0,fun i => isEmptyElim i,fun i => isEmptyElim i⟩
  | inr hi =>
    obtain ⟨J,hJ,k,g,hg,hs⟩ := refine_cover ho hc
    obtain ⟨c,rc,eqc⟩ := split_principal (F := fun a b => F (k a) (k b)) hg
      (fun a b => (hr _ _).mono (inter_subset_inter (hs a) (hs b)))
      (fun a b t x ha hb ht => he _ _ _ x ha.1 (hs a ha) (hs b hb) (hs t ht))
    have chooseD (x : M) (hx : x ∈ A.carrier) := principal_cover hg hx
    let b (i : ι) (x : M) := if hx : x ∈ A.carrier then
      let j := (chooseD x hx).choose
      c j x + F (k j) i x else 0
    have val (i : ι) (a : J) (x : M) (hi : x ∈ U i) (ha : x ∈ A.D (g a)) :
        b i x = c a x + F (k a) i x := by
      rw [show b i x = _ from dite_eq_left ha.1]
      let j := (chooseD x ha.1).choose
      have hj : x ∈ A.D (g j) := (chooseD x ha.1).choose_spec
      change c j x + F (k j) i x = _
      linear_combination he _ _ _ x ha.1 (hs a ha) (hs j hj) hi - eqc a j x ha hj
    refine ⟨b,?_,?_⟩
    · intro i
      apply Reg.local
      intro x hx hx'
      obtain ⟨a,ha⟩ := chooseD x hx
      refine ⟨A.D (g a),Open.principal _ _,ha,?_⟩
      exact (((rc a).mono inter_subset_right).add ((hr (k a) i).mono
        (fun _ h => ⟨hs a h.2,h.1⟩))).congr fun y _ hy => (val i a y hy.1 hy.2).symm
    intro i j x hx hi hj
    obtain ⟨a,ha⟩ := chooseD x hx
    rw [val i a x hi ha,val j a x hj ha]
    linear_combination he _ _ _ x hx (hs a ha) hi hj

end K3HermanRings.Cech.Affine
end
