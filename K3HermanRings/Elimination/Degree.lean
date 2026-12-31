module

public import K3HermanRings.Penteract.Good
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.Tactic

/-! # A finite-dimensional criterion for an empty projective zero set -/

@[expose] public noncomputable section

namespace K3HermanRings.Elimination

open Penteract MvPolynomial Set
open scoped Topology Real



abbrev V := Tensor5 ℂ
abbrev P := MvPolynomial Word ℂ
abbrev forms (n : ℕ) := homogeneousSubmodule Word ℂ n

def EmptyAt (G : Set (V → P)) (s : V) :=
  ∀ y : V, (∀ f ∈ G, eval y (f s) = 0) → y = 0

def ideal (G : Set (V → P)) (s : V) : Ideal P := Ideal.span ((fun f => f s) '' G)

variable {G : Set (V → P)} {s : V}

theorem eval_zero {y : V} (he : ∀ f ∈ G, eval y (f s) = 0) :
    ∀ p ∈ ideal G s, eval y p = 0 := by
  simp only [← aeval_eq_eval,← mem_zeroLocus_iff,ideal,zeroLocus_span,mem_ofPred,forall_mem_image]
  simpa only [aeval_eq_eval] using he

theorem degree (h : EmptyAt G s) :
    ∃ n : ℕ, ∀ p ∈ forms n, p ∈ ideal G s := by
  let J : Ideal P := Ideal.span (range X)
  have hj : J ≤ (ideal G s).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    apply mem_vanishingIdeal_iff.mpr
    intro y hy
    have he := h y (by
      intro f hf
      have hp : f s ∈ ideal G s := Ideal.subset_span (mem_image_of_mem _ hf)
      simpa only [aeval_eq_eval] using mem_zeroLocus_iff.mp hy _ hp)
    simp [he]
  have hg : J.FG :=
    Submodule.fg_def.mpr ⟨_,finite_range (X : Word → P),rfl⟩
  obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hj hg
  refine ⟨n,fun p hp => hn ?_⟩
  change p ∈ (Submodule.span P (range (X : Word → P)))^n
  change p ∈ homogeneousSubmodule Word ℂ n at hp
  rw [← homogeneousSubmodule_one_pow,homogeneousSubmodule_one_eq_span_X,
    Submodule.span_pow] at hp
  rw [Submodule.span_pow]
  exact Submodule.span_le_restrictScalars ℂ P _ hp

theorem empty_of_degree {n : ℕ} (h : ∀ p ∈ forms n, p ∈ ideal G s) : EmptyAt G s := by
  intro y hy
  funext i
  have he := eval_zero hy _ (h _ (isHomogeneous_X_pow (R := ℂ) i n))
  simp only [map_pow,eval_X] at he
  exact (eq_zero_of_pow_eq_zero he)

end K3HermanRings.Elimination
end
