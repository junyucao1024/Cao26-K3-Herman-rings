module

public import K3HermanRings.Paper.Currents
public import K3HermanRings.Maximal.Support
import Mathlib.Tactic

/-! # The canonical probability and the Green product -/

@[expose] public noncomputable section

namespace K3HermanRings.Paper

open Projective Penteract Set Filter MeasureTheory
open scoped Topology Real ENNReal

variable {s : Param}

/-- Normalization of the volume read from any nonzero holomorphic two-form. -/
def Canonical (μ : Measure (Surface s)) :=
  IsProbabilityMeasure μ ∧ μ.IsOpenPosMeasure ∧
  (∀ η : Residue.TwoForm s, Volume.Nonzero η →
    (∃ m, Volume.Induced η m) ∧ ∀ m, Volume.Induced η m → (m univ)⁻¹ • m = μ) ∧
  ∀ f : Surface s ≃ₜ Surface s, Volume.Charts f.symm → MeasurePreserving f μ μ

/-- Shannon entropy of a countable partition given by a labelling. -/
def entropyOf {X ι : Type} [MeasurableSpace X] (μ : Measure X) (a : X → ι) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (Real.negMulLog (μ.real (a ⁻¹' {i})))

def ksEntropy {X : Type} [MeasurableSpace X] (T : X → X) (μ : Measure X) : ℝ≥0∞ :=
  ⨆ (a : X → ℕ) (_ : Measurable a) (_ : entropyOf μ a ≠ ∞),
    ⨅ n : ℕ, entropyOf μ (fun x (k : Fin (n+1)) => a (T^[k] x)) / (n + 1)

def Maximizes (T : Surface s ≃ₜ Surface s) (ν : ProbabilityMeasure (Surface s)) :=
  MeasurePreserving T ν ν ∧ (ksEntropy T ν : EReal) = Dynamics.coverEntropy T univ

def pullCoord (T : Surface s ≃ₜ Surface s) (n : ℤ) (j : CPhase → Surface s) (x : CPhase)
    (i : Fin 4) := affineAt (coordinate i ∘ (T ^ n) ∘ j) x

/-- In a chart, express the normalized product of pullbacks of the
polarization by the sum of squared Jacobians. -/
def Mixed (T : Surface s ≃ₜ Surface s) (ω : Residue.TwoForm s)
    (D : ℕ → ℕ → Surface s → ℝ) :=
  ∀ ⦃U j⦄, Chart U j → ∀ ⦃x⦄, x ∈ U → ∀ n m,
    ‖ω.val j x‖^2 * D n m (j x) = Green.q^m * ∑ l, Green.q^n * ∑ i,
      Calculus.cross (pullCoord T n j x i) (pullCoord T (-(m:ℤ)) j x l) x

/-- Both exponents tend to infinity independently. -/
def GreenProduct (T : Surface s ≃ₜ Surface s) (ν : ProbabilityMeasure (Surface s)) :=
  ∃ (ω : Residue.TwoForm s) (m : Measure (Surface s)) (D : ℕ → ℕ → Surface s → ℝ),
    (∀ ⦃U j⦄, Chart U j → ∀ ⦃x⦄, x ∈ U → ω.val j x ≠ 0) ∧
    Volume.Induced ω m ∧ Mixed T ω D ∧ (∀ n k, Continuous (D n k)) ∧
    ∀ A : C(Surface s,ℝ), Tendsto (fun b : ℕ × ℕ =>
      (∫ p, A p * D b.1 b.2 p ∂m) / (12 * π^2)) atTop (𝓝 (∫ p, A p ∂(ν : Measure (Surface s))))

section Proofs

open Volume Deck Intersection Pencil K3HermanRings.Lattice

theorem canonical (h : Good s) : Canonical (probability h) :=
  ⟨inferInstance,inferInstance,
    fun η hn => ⟨induced_exists h η,fun _ hm => independent h hn hm⟩,
    fun _ hf => prob_invariant h hf⟩

theorem ks_iff (T : Surface s ≃ₜ Surface s) (ν : ProbabilityMeasure (Surface s)) :
    Maximizes T ν ↔ TauCeti.IsMeasureOfMaximalEntropy T ν := by
  have hlabel (a : Surface s → ℕ) (n : ℕ) :
      TauCeti.iteratedPartitionLabel T a n = fun x (k : Fin n) => a (T^[k] x) :=
    funext fun x => funext fun k => TauCeti.iteratedPartitionLabel_apply T a n x k
  simp only [TauCeti.isMeasureOfMaximalEntropy_def,TauCeti.mem_invariantProbabilities,
    TauCeti.measureEntropy_def,TauCeti.partitionEntropyRate_def,hlabel,
    TauCeti.countablePartitionEntropy_def,Maximizes,ksEntropy,entropyOf]

theorem mixed (h : Good s) : Mixed (T h) (Residue.canonical h) (Wedge.density h true) := by
  intro U j hj x hx n m
  rw [Wedge.density,mul_left_comm,Finset.mul_sum]
  refine congrArg (Green.q^m * ·) (Finset.sum_congr rfl ?_)
  intro l _
  rw [Wedge.against,mul_left_comm,Finset.mul_sum]
  refine congrArg (Green.q^n * ·) (Finset.sum_congr rfl ?_)
  intro i _
  simp only [pullCoord,coord_eq]
  exact mixed_eq h (shift h n (H s i)) (shift h (-(m:ℤ)) (H s l)) hj hx
    (digit_ne _) (digit_ne _)

theorem maximal (h : Good s) : ∃ ν, GreenProduct (T h) ν ∧ Maximizes (T h) ν ∧
    Disjoint (ν : Measure (Surface s)).support (fatou (T h)) := by
  obtain ⟨ν,hp,hm⟩ := Wedge.exists_product h
  exact ⟨ν,⟨Residue.canonical h,area h,Wedge.density h true,
    fun _ _ hj _ hx => Residue.nonvanishing h hj hx,induced_canonical h,mixed h,
    Wedge.continuous h true,hp⟩,(ks_iff _ _).mpr hm,hp.away h⟩

end Proofs
end K3HermanRings.Paper
end
