module

public import K3HermanRings.Double.Weights
import Mathlib.Tactic

/-! # Connectivity of the charts excluding a fixed monomial -/

@[expose] public noncomputable section

namespace K3HermanRings.Double

open Projective Geometry Cover Model Penteract Deck Intersection Set Filter Cech MvPolynomial
open scoped Topology

variable {s : Param} {p : Surface s} {e b : Indices}

/- A pole common to two charts excludes the character on their overlap.
For poles on opposite sides of the same coordinate we use the other
coordinate. This is the only place the second negative twist is needed. -/
variable {v : Indices → Coeff} {k : Key} {i j : Digit}

theorem equal_side (hs : ∀ e b, supported e b (v b - v e))
    (hi : (turn e k).1 i < 0) (hb : e i = b i) : v e k = v b k := by
  by_contra he
  exact hi.not_ge (hs e b k (by rw [sub_apply]; exact sub_ne_zero.mpr (Ne.symm he)) i hb)

theorem equal_cross (hs : ∀ e b, supported e b (v b - v e))
    (hi : (turn e k).1 i < 0) (hj : (turn b k).1 j < 0) (hn : i ≠ j) :
    v e k = v b k := by
  let a : Indices := fun l => if l = i then e i else b l
  exact (equal_side (b := a) hs hi (by simp [a])).trans
    (equal_side (b := a) hs hj (by simp [a,Ne.symm hn])).symm

theorem odd_twist (hi : (turn e k).1 i < 0) (hj : (turn b k).1 i < 0) (hn : e i ≠ b i) :
    0 < k.2.val := by
  simp only [turn] at hi hj
  have ht : ∀ a b : Digit, a ≠ b → (a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = 0) := by decide
  rcases ht _ _ hn with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [ite_eq_left h₁] at hi
    rw [ite_eq_right h₂] at hj
    omega
  · rw [ite_eq_right h₁] at hi
    rw [ite_eq_left h₂] at hj
    omega

theorem other_pole (k : Key) (hk : 0 < k.2.val) (j : Digit) :
    ∃ a : Indices, (turn a k).1 j < 0 := by
  by_cases hh : k.1 j < 0
  · exact ⟨0,by simpa [turn] using hh⟩
  refine ⟨1,?_⟩
  simp [turn]
  omega

theorem obstruction (hs : ∀ e b, supported e b (v b - v e))
    (he : ¬ allowed e e k) (hb : ¬ allowed b b k) : v e k = v b k := by
  simp only [allowed,forall_true_left,not_forall,not_le] at he hb
  obtain ⟨i,hi⟩ := he
  obtain ⟨j,hj⟩ := hb
  by_cases hij : i = j
  · subst j
    by_cases hn : e i = b i
    · exact equal_side hs hi hn
    obtain ⟨a,ha⟩ := other_pole k (odd_twist hi hj hn) (i+1)
    have ht : i ≠ i+1 := by simp
    exact (equal_cross hs hi ha ht).trans (equal_cross hs hj ha ht).symm
  exact equal_cross hs hi hj hij

end K3HermanRings.Double
end
