module

public import K3HermanRings.Double.Weights
public import K3HermanRings.Double.Reduce
import Mathlib.Tactic

/-! # Lifting plane polynomials to finite Laurent sums -/

@[expose] public noncomputable section

namespace K3HermanRings.Double

open Projective Geometry Cover Model Penteract Deck Intersection Set Filter Cech MvPolynomial
open scoped Topology

variable {s : Param} {p : Surface s} {e b : Indices}

variable {f g : Surface s → ℂ}

def Series (e b : Indices) (f : Surface s → ℂ) :=
  ∃ c : Coeff, supported e b c ∧ EqOn (expansion s c) f (core s)

theorem Series.add (hf : Series e b f) (hg : Series e b g) :
    Series e b (fun x => f x + g x) := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨c,hc,hc'⟩ := hg
  refine ⟨a+c,?_,fun x hx => ?_⟩
  · intro k hk
    by_cases h : a k = 0
    · exact hc k (by simpa [h] using hk)
    exact ha k h
  rw [map_add,Pi.add_apply,he hx,hc' hx]

theorem Series.congr (hf : Series e b f) (he : EqOn f g (core s)) : Series e b g := by
  obtain ⟨a,ha,ha'⟩ := hf
  exact ⟨a,ha,ha'.trans he⟩

theorem atom (e b : Indices) (s : Param) (k : Key) (z : ℂ)
    (hk : ∀ i, e i = b i → 0 ≤ k.1 i) :
    Series e b (fun x : Surface s => z * localTerm e k x) := by
  refine ⟨Finsupp.single (turn e k) z,?_,?_⟩
  · intro j hj
    have he : turn e k = j := by
      by_contra hn
      exact hj (Finsupp.single_eq_of_ne (Ne.symm hn))
    rw [← he]
    unfold allowed
    rw [turn_twice]
    exact hk
  intro x hx
  rw [expansion,Finsupp.linearCombination_single,Pi.smul_apply,smul_eq_mul,change_term hx]

def shift (k : Key) (i : Digit) : Key :=
  (fun j => k.1 j + if i = j then 1 else 0,k.2)

theorem local_shift (hp : p ∈ core s) (e : Indices) (k : Key) (i : Digit) :
    localTerm e (shift k i) p = Y e p i * localTerm e k p := by
  fin_cases i <;> simp [localTerm,mon,shift,zpow_add₀ (Y_ne hp e 0),
    zpow_add₀ (Y_ne hp e 1)] <;> ring

theorem plane (s : Param) (e b : Indices) (r : PlanePoly) (k : Key)
    (hk : ∀ i, e i = b i → 0 ≤ k.1 i) :
    Series e b (fun x : Surface s => aeval (Y e x) r * localTerm e k x) := by
  induction r using MvPolynomial.induction_on generalizing k with
  | C c => simpa using atom e b s k c hk
  | add r t hr ht =>
    exact ((hr k hk).add (ht k hk)).congr fun x _ => by rw [map_add,add_mul]
  | mul_X r i hr =>
    have ht (j : Digit) (hj : e j = b j) : 0 ≤ (shift k i).1 j := by
      apply add_nonneg (hk j hj)
      split <;> simp
    exact (hr _ ht).congr fun x hx => by simp only [map_mul,aeval_X,local_shift hx,mul_assoc]

end K3HermanRings.Double
end
