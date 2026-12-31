module

public import K3HermanRings.Projective.Surface
import Mathlib.Tactic

/-!
# The symmetry in all five slots

Any four-factor model and any projection to a pair can be placed in
the same order. The last slot need not remain the original equation slot.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Penteract

open Function Model

def relabel (s : Param) (σ : Equiv.Perm Slot) : Param := fun k => s (k ∘ σ.symm)

theorem relabel_contract (s : Param) (σ : Equiv.Perm Slot) (x : Five ℂ) :
    contract (baseChange (relabel s σ)) x = contract (baseChange s) (x ∘ σ.symm) := by
  let e : Equiv.Perm Word := σ.arrowCongr (Equiv.refl Digit)
  rw [contract,contract]
  conv => rhs; rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (s (k ∘ σ.symm) : ℂ) * (∏ i, x i (k i)) =
    (s (k ∘ σ.symm) : ℂ) * ∏ i, x (σ.symm i) (k (σ.symm i))
  rw [Equiv.prod_comp σ.symm (fun i => x i (k i))]

variable {s : Param}

theorem Good.relabel (h : Good s) (σ : Equiv.Perm Slot) : Good (relabel s σ) := by
  constructor
  · rintro ⟨x,hx,hc⟩
    refine h.1 ⟨x ∘ σ.symm,fun _ => hx _,?_⟩
    intro i a
    simpa only [relabel_contract,update_comp_equiv,Equiv.symm_symm,Equiv.apply_symm_apply] using
      hc (σ.symm i) a
  · rintro ⟨i,j,hij,x,hx,hr⟩
    refine h.2 ⟨σ i,σ j,σ.injective.ne hij,x ∘ σ.symm,fun _ => hx _,?_⟩
    intro a b
    simpa only [relabel_contract,update_comp_equiv,Equiv.symm_symm] using hr a b

def interchange : Equiv.Perm Slot := (Equiv.swap 0 1).trans (Equiv.swap 2 3)

def transpose (s : Param) := relabel s interchange

theorem transpose_eqns (s : Param) (x y : VPair) : eqns (transpose s) x y = eqns s y x := by
  funext i
  unfold eqns equations form transpose
  rw [relabel_contract]
  congr 1
  funext j
  fin_cases j <;> rfl

@[simp] theorem transpose_twice (s : Param) : transpose (transpose s) = s := by
  funext k
  unfold transpose relabel
  congr 1
  funext i
  fin_cases i <;> rfl

theorem Good.transpose (h : Good s) : Good (transpose s) := h.relabel _

theorem transpose_locus (s : Param) (p : Ambient) :
    p.swap ∈ locus (transpose s) ↔ p ∈ locus s := by
  simp [locus,transpose_eqns]

end K3HermanRings.Penteract
end
