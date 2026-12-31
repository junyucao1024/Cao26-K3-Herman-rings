module

public import K3HermanRings.Numerals
public import K3HermanRings.Paper.Measures
public import K3HermanRings.Paper.Domains
public import K3HermanRings.Elimination.Detector
import Mathlib.Tactic

/-! # The example and the two measures on the same surface -/

@[expose] public noncomputable section

open scoped K3HermanRings.Numerals

namespace K3HermanRings.Paper

open Projective Penteract Set Filter MeasureTheory
open scoped Topology Real ENNReal

variable {s : Param}

/-- The fibers determine the two deck involutions even at branch points. -/
def DeckPair (A B T : Surface s ≃ₜ Surface s) :=
  RegularMap A ∧ RegularMap B ∧ Function.Involutive A ∧ Function.Involutive B ∧
  (∀ p, {q : Surface s | q.val.2 = p.val.2} = {p,A p}) ∧
  (∀ p, {q : Surface s | q.val.1 = p.val.1} = {p,B p}) ∧
  (∀ p, T p = B (A p)) ∧ RegularMap T ∧ RegularMap T.symm ∧
  ∀ η : Residue.TwoForm s, ∀ ⦃U j⦄, Chart U j → ∀ ⦃x⦄, x ∈ U →
    η.val (A ∘ j) x = -η.val j x ∧ η.val (B ∘ j) x = -η.val j x ∧
      η.val (T ∘ j) x = η.val j x

def ComplexDynamics (T : Surface s ≃ₜ Surface s) :=
  Action T ∧ Dynamics.coverEntropy T univ = (Real.log (7 + 4 * √3) : EReal) ∧
  0 < Dynamics.coverEntropy T univ ∧ GreenLimits T ∧
  ∃ ν, GreenProduct T ν ∧ Maximizes T ν ∧ Disjoint (ν : Measure (Surface s)).support (fatou T)

def RealEntropy (T : Surface s ≃ₜ Surface s) :=
  Dynamics.coverEntropy T (realLocus s) = 0 ∧
  ∃ h : MapsTo T (realLocus s) (realLocus s),
    Dynamics.coverEntropy (h.restrict T (realLocus s) (realLocus s)) univ = 0

def Measures (T : Surface s ≃ₜ Surface s) (W₀ W₁ : Set (Surface s)) :=
  ∃ μ : Measure (Surface s), Canonical μ ∧ MeasurePreserving T μ μ ∧
    (0 < μ W₀ ∧ μ W₀ < 1) ∧ (0 < μ W₁ ∧ μ W₁ < 1) ∧ ¬ Ergodic T μ ∧
    ∀ ν, Maximizes T ν →
      let S := (ν : Measure (Surface s)).support
      Disjoint S (fatou T) ∧ Disjoint S (W₀ ∪ W₁) ∧ Disjoint S (realLocus s) ∧
        μ S < 1 ∧ 0 < μ Sᶜ

/-- All conclusions hold simultaneously, for a single parameter and the same automorphism. -/
def ExampleAt (s : Param) (α : Phase) (γ r : ℝ) :=
  Good s ∧ K3 s ∧ PicardBound s ∧ 0 < γ ∧ AngleDC γ α ∧ 0 < r ∧
  ∃ (A B T : Surface s ≃ₜ Surface s) (j k : CPhase → Surface s),
    DeckPair A B T ∧ ComplexDynamics T ∧ RealEntropy T ∧
    RotationDomains A T α r j k ∧ Coupled A T r j k ∧ Measures T (j '' annuli r) (k '' annuli r)

section Proofs

open Deck

theorem pair (h : Good s) : DeckPair (A h) (B h) (T h) :=
  ⟨A_regular h,B_regular h,involutive_A h,involutive_B h,A_fiber h,B_fiber h,
   step h,T_regular h,T_inv_regular h,fun η _ _ hj _ hx => η.signs h hj hx⟩

theorem complex_dynamics (h : Good s) : ComplexDynamics (T h) :=
  ⟨action h,complex_entropy h,entropy_positive h,green_limits h,maximal h⟩

theorem measures (R : Realization) : Measures R.action R.W₀ R.W₁ := by
  obtain ⟨ht,h₀,h₁,hν⟩ := R.canonical_volume
  refine ⟨_,canonical R.good,ht,h₀,h₁,hν,?_⟩
  intro ν hν
  have hm := (ks_iff _ _).mp hν
  have hs := maximizing_disjoint R.good hm
  exact ⟨hs,hs.mono_right R.domains_fatou,R.maximal_avoids_real hm,R.support hm⟩

theorem realize (R : Realization) : ExampleAt R.s (radians R.a) (2*π*R.γ) R.r :=
  ⟨R.good,k3 R.good,picard_bound R.good,R.radian_vector.1,R.radian_vector.2,R.first.pos,
   A R.good,B R.good,R.action,R.j₀,R.j₁,pair R.good,complex_dynamics R.good,
   ⟨R.real_entropy,(T_regular R.good).maps_real,R.real_action_entropy⟩,rotations R,coupled R,measures R⟩

end Proofs
end K3HermanRings.Paper
end
