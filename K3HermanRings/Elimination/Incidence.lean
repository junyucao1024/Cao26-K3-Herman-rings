module

public import K3HermanRings.Elimination.Cone
import Mathlib.Tactic

/-! # Both bad incidences as projective linear sections -/

@[expose] public noncomputable section

namespace K3HermanRings.Elimination

open Penteract MvPolynomial Set
open scoped Topology Real



open Segre.Multi Function

def original : Row := ⟨fun _ => 1,id⟩

def insertAt (r : Row) (i : Slot) (a : PairVec ℂ) (d : Digit) : Row :=
  ⟨fun w => r.c w * a (r.u w i),fun w => update (r.u w) i d⟩

theorem original_value (s : V) (u : Five ℂ) :
    eval (pure u) (linear original s) = contract s u := by simp [eval_linear,original,contract,Segre.Multi.pure]

theorem insert_value (s : V) (u : Five ℂ) (r : Row) (i : Slot) (a : PairVec ℂ) (d : Digit) :
    eval (pure u) (linear (insertAt r i a d) s) =
      u i d * eval (pure (update u i a)) (linear r s) := by
  rw [eval_linear,eval_linear,Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have he : rest (update u i a) (r.u w) i = rest u (r.u w) i := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [update_of_ne (Finset.mem_erase.mp hj).1]
  have hh : pure u (update (r.u w) i d) = rest u (r.u w) i * u i d :=
    congrFun (slice_val u (r.u w) i) d
  simp only [insertAt,hh,pure_val (update u i a) (r.u w) i,update_self,he]
  ring

def jets : Set Row := {r | ∃ i a d, r = insertAt original i a d}

theorem critical (s : V) : Excludes jets s ↔ ¬ Critical s := by
  apply not_congr
  refine exists_congr fun u => and_congr_right fun hu => ?_
  constructor
  · intro h i a
    obtain ⟨d,hd⟩ := Function.ne_iff.mp (hu i)
    have hh := h _ (show insertAt original i a d ∈ jets from ⟨i,a,d,rfl⟩)
    rw [insert_value,original_value] at hh
    exact (mul_eq_zero.mp hh).resolve_left hd
  · rintro h _ ⟨i,a,d,rfl⟩
    rw [insert_value,original_value,h,mul_zero]

def double (i j : Slot) : Set Row :=
  {r | ∃ a b d e, r = insertAt (insertAt original j b e) i a d}

theorem vanish (s : V) (i j : Slot) (h : i ≠ j) :
    Excludes (double i j) s ↔
      ¬ ∃ u : Five ℂ, Penteract.Proper u ∧ ∀ a b, contract s (update (update u i a) j b) = 0 := by
  apply not_congr
  refine exists_congr fun u => and_congr_right fun hu => ?_
  constructor
  · intro he a b
    obtain ⟨d,hd⟩ := Function.ne_iff.mp (hu i)
    obtain ⟨e,he'⟩ := Function.ne_iff.mp (hu j)
    have hh := he _ (show insertAt (insertAt original j b e) i a d ∈ double i j
      from ⟨a,b,d,e,rfl⟩)
    rw [insert_value,insert_value,original_value,update_of_ne h.symm] at hh
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hd)).resolve_left he'
  · rintro he _ ⟨a,b,d,e,rfl⟩
    rw [insert_value,insert_value,original_value,he,mul_zero,mul_zero]

end K3HermanRings.Elimination
end
