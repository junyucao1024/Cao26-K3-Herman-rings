module

public import K3HermanRings.Cover.Formula
import Mathlib.Tactic

/-!
# The two real deck transformations and their ordered composition

A fixes (y,w). B fixes (x,z). T applies A first.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Deck

open Projective Cover Penteract

variable {s : Param}

def interchange (s : Param) (p : Surface s) : Surface (transpose s) :=
  ⟨p.val.swap,(transpose_locus s _).mpr p.property⟩

def restore (s : Param) (p : Surface (transpose s)) : Surface s :=
  ⟨p.val.swap,(transpose_locus s p.val.swap).mp p.property⟩

theorem interchange_regular (s : Param) : RegularMap (interchange s) := by
  intro _ _ _
  refine ⟨_,_,Poly.const 1,swap_poly,by norm_num,?_⟩
  intro x p hx _
  exact ⟨hx.second,hx.first,congrArg Prod.swap hx.eq⟩

theorem restore_regular (s : Param) : RegularMap (restore s) := by
  intro _ _ _
  refine ⟨_,_,Poly.const 1,swap_poly,by norm_num,?_⟩
  intro x p hx _
  exact ⟨hx.second,hx.first,congrArg Prod.swap hx.eq⟩

def switch (s : Param) : Surface s ≃ₜ Surface (transpose s) :=
  ⟨⟨interchange s,restore s,fun _ => rfl,fun _ => rfl⟩,(interchange_regular s).continuous,
    (restore_regular s).continuous⟩

variable (h : Good s)

def A : Surface s ≃ₜ Surface s :=
  ⟨⟨swapFirst h,swapFirst h,swapFirst_involutive h,swapFirst_involutive h⟩,
    (swapFirst_regular h).continuous,(swapFirst_regular h).continuous⟩

def B : Surface s ≃ₜ Surface s :=
  ((switch s).trans (A h.transpose)).trans (switch s).symm

def T : Surface s ≃ₜ Surface s := (A h).trans (B h)

theorem A_regular : RegularMap (A h) := swapFirst_regular h

theorem B_regular : RegularMap (B h) :=
  (restore_regular s).comp ((A_regular h.transpose).comp (interchange_regular s))

theorem T_regular : RegularMap (T h) := (B_regular h).comp (A_regular h)
theorem T_inv_regular : RegularMap (T h).symm := (A_regular h).comp (B_regular h)

theorem involutive_A : Function.Involutive (A h) := swapFirst_involutive h

theorem involutive_B : Function.Involutive (B h) :=
  fun p => congrArg (restore s) (involutive_A h.transpose (interchange s p))

@[simp] theorem A_A (p : Surface s) : A h (A h p) = p := involutive_A h p
@[simp] theorem B_B (p : Surface s) : B h (B h p) = p := involutive_B h p
@[simp] theorem symm_A : (A h).symm = A h := Homeomorph.ext fun _ => rfl
@[simp] theorem symm_B : (B h).symm = B h := Homeomorph.ext fun _ => rfl

theorem step (p : Surface s) : T h p = B h (A h p) := rfl
theorem back (p : Surface s) : (T h).symm p = A h (B h p) := rfl

theorem reverse (p : Surface s) : A h (T h (A h p)) = (T h).symm p := by
  rw [step,A_A,back]

theorem reverses (p : Surface s) : T h (A h p) = A h ((T h).symm p) := by
  rw [step,A_A,back,A_A]

@[simp] theorem A_fixes (p : Surface s) : (A h p).val.2 = p.val.2 := rfl
@[simp] theorem B_fixes (p : Surface s) : (B h p).val.1 = p.val.1 := rfl

theorem A_flips {p q : Surface s} (he : p.val.2 = q.val.2) (hn : p ≠ q) : A h p = q := by
  have hq : q.val.1 ∈ above s p.val.2 := he.symm ▸ q.property
  have hp : p.val.1 ∈ above s p.val.2 := p.property
  have hne : p.val.1 ≠ q.val.1 := fun hh => hn (Subtype.ext (Prod.ext hh he))
  exact Subtype.ext (Prod.ext ((pencil_proper h (valid_rep p.val.2)).flip hp hq hne) he)

theorem B_flips {p q : Surface s} (he : p.val.1 = q.val.1) (hn : p ≠ q) : B h p = q :=
  congrArg (restore s) (A_flips h.transpose (p := switch s p) (q := switch s q) he
    ((switch s).injective.ne hn))

theorem A_fiber (p : Surface s) :
    {q : Surface s | q.val.2 = p.val.2} = {p,A h p} := by
  ext q
  simp only [Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
  exact ⟨fun he => or_iff_not_imp_left.mpr (fun hn => (A_flips h he.symm (Ne.symm hn)).symm),
    fun he => he.elim (fun e => e.symm ▸ rfl) (fun e => e.symm ▸ A_fixes h p)⟩

theorem B_fiber (p : Surface s) :
    {q : Surface s | q.val.1 = p.val.1} = {p,B h p} := by
  ext q
  simp only [Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
  exact ⟨fun he => or_iff_not_imp_left.mpr (fun hn => (B_flips h he.symm (Ne.symm hn)).symm),
    fun he => he.elim (fun e => e.symm ▸ rfl) (fun e => e.symm ▸ B_fixes h p)⟩

end K3HermanRings.Deck
end
