module

public import K3HermanRings.Wedge.Diagonal
import Mathlib.Tactic

/-! # The Green product is a probability of maximal entropy -/

@[expose] public noncomputable section

namespace K3HermanRings.Wedge

open Projective Geometry Model Penteract Deck Intersection Pencil Set Filter MeasureTheory
  K3HermanRings.Lattice Volume Green K3HermanRings.Maximal
open scoped Topology Real ContDiff

variable {s : Param}

open TauCeti

variable (h : Good s) (A : C(Surface s,ℝ)) {ν : ProbabilityMeasure (Surface s)}

theorem average_eval (N : ℕ) :
    (∫ p, A p ∂(averages (T h).continuous (laws h) N : Measure (Surface s))) =
    ((N+1:ℕ):ℝ)⁻¹ * ∑ j ∈ Finset.range (N+1), sample h (N-j) j A := by
  refine (integral_measureOrbitAverage (T h).measurable ⟨laws h N,inferInstance⟩ A (N+1)).trans ?_
  refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
  rw [sample,Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  rfl

theorem identify (hv : Limits h ν) :
    Tendsto (fun j : ℕ × ℕ => sample h j.1 j.2 A) atTop
      (𝓝 (∫ p, A p ∂(ν : Measure (Surface s)))) := by
  obtain ⟨L,hL⟩ := sample_limit h A
  let f := fun μ : ProbabilityMeasure (Surface s) => ∫ p, A p ∂(μ : Measure (Surface s))
  let g := averages (T h).continuous (laws h)
  have hh : Tendsto f (map g times) (𝓝 L) := by
    rw [tendsto_map'_iff]
    apply Tendsto.mono_left _ times_top
    simp only [Function.comp_def,f,g,average_eval]
    exact diagonal (f := fun n m => sample h n m A) (norm_nonneg A) (fun n m => sample_bound h n m A) hL
  have hc : Continuous f := ProbabilityMeasure.continuous_integral
    (BoundedContinuousFunction.mkOfCompact A)
  have : (𝓝 ν ⊓ map g times).NeBot := hv
  have he : f ν = L := tendsto_nhds_unique
    ((hc.tendsto ν).mono_left (inf_le_left (b := map g times))) (hh.mono_left inf_le_right)
  rw [← he] at hL
  exact hL

/-- Weak product of the two Green currents for the polarization
∑ Hᵢ / √(12π²). Both indices vary independently. -/
def Product (h : Good s) (ν : ProbabilityMeasure (Surface s)) :=
  ∀ A : C(Surface s,ℝ), Tendsto (fun j : ℕ × ℕ =>
    pair h true j.1 j.2 A / (12 * π^2)) atTop (𝓝 (∫ p, A p ∂(ν : Measure (Surface s))))

theorem product_of_limits (hv : Limits h ν) : Product h ν := by
  intro A
  have ht := (identify h A hv).mul ((total_limit h).comp (fst_top.atTop_add_atTop snd_top))
  have hp : 12 * π^2 ≠ 0 := by positivity
  have hr := ht.div_const (12*π^2)
  rw [mul_div_cancel_right₀ _ hp] at hr
  refine hr.congr fun j => ?_
  simp only [sample_integral,Function.comp_apply,div_mul_cancel₀ _ (total_pos h _).ne']

theorem exists_product : ∃ ν : ProbabilityMeasure (Surface s),
    Product h ν ∧ IsMeasureOfMaximalEntropy (T h) ν := by
  obtain ⟨ν,hv⟩ := exists_limit h
  exact ⟨ν,product_of_limits h hv,hv.maximizes⟩

theorem Product.unique {μ : ProbabilityMeasure (Surface s)}
    (hv : Product h ν) (hμ : Product h μ) : ν = μ := by
  apply Subtype.ext
  change (ν : Measure (Surface s)) = (μ : Measure (Surface s))
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact tendsto_nhds_unique (hv f.toContinuousMap) (hμ f.toContinuousMap)

theorem Product.maximal (hv : Product h ν) : IsMeasureOfMaximalEntropy (T h) ν := by
  obtain ⟨μ,hμ,he⟩ := exists_product h
  rwa [Product.unique h hv hμ]

end K3HermanRings.Wedge
end
