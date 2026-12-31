module

public import K3HermanRings.Slicing.Bowen
import Mathlib.Tactic

/-! # Bounding the total degree by the size of a dynamical cover -/

public noncomputable section

namespace K3HermanRings.Slicing

open Metric Filter Set Reparam MeasureTheory Projective Geometry Intersection Pencil
  Penteract Deck K3HermanRings.Lattice Orbit Dynamics
open scoped Topology Real

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {F : X → X}
  {μ : Measure X} {f : X → ℝ} {B ε : ℝ} {n : ℕ}

theorem cover_integral (hc : Continuous F) (hf : Integrable f μ) (hp : ∀ x, 0 ≤ f x)
    {S : Finset X} (hs : IsDynCoverOf F univ (relation X ε) n S)
    (h : ∀ x, ∫ y in bowen F ε n x, f y ∂μ ≤ B) : ∫ y, f y ∂μ ≤ (S.card : ℝ) * B := by
  let g x := (bowen F ε n x).indicator f
  have hi (x) : Integrable (g x) μ := hf.indicator (bowen_open hc _ _ _).measurableSet
  have he (y) : f y ≤ ∑ x ∈ S, g x y := by
    obtain ⟨x,hx,hy⟩ := hs (mem_univ y)
    have hv : y ∈ bowen F ε n x := mem_dynEntourage.mp hy
    have hh := Finset.single_le_sum (f := fun z => g z y)
      (fun z _ => indicator_nonneg (fun w _ => hp w) _) hx
    rwa [show g x y = f y from indicator_of_mem hv f] at hh
  apply le_trans (integral_mono hf (integrable_finsetSum _ (fun x _ => hi x)) he)
  rw [integral_finsetSum _ (fun x _ => hi x)]
  calc
    _ ≤ ∑ _ ∈ S, B := Finset.sum_le_sum fun x _ => by
      unfold g
      rw [integral_indicator (bowen_open hc _ _ x).measurableSet]
      exact h x
    _ = _ := by simp

variable {s : Param} {L δ : ℝ} {d m : ℕ} {h : Good s}

theorem degree_cover (blk : Block (T h) L d m δ ε) :
    ∃ η > 0, ∀ (n : ℕ) (S : Finset (Surface s)),
      IsDynCoverOf (T h) univ (relation _ η) (d*m*n+1) S →
        12 * π^2 * growth^(d*m*n) ≤
          16 * localCost d δ * cost d m L ^ n * (S.card:ℝ) := by
  obtain ⟨η,hη,hh⟩ := bowen_mass blk
  refine ⟨η,hη,?_⟩
  intro n S hs
  have he (i j) : entry h (H s j) (d*m*n) i ≤
      (S.card:ℝ) * (localCost d δ * cost d m L ^ n) := by
    rw [entry,mass_symm,mass_eq]
    exact cover_integral (T h).continuous (mixed_integrable h _ _)
      (mixed_nonneg h _ _) hs fun p => hh _ p _ _
  apply (degree_pos h _).trans
  apply le_trans (b := ∑ _ : Ax, ∑ _ : Ax, (S.card:ℝ) * (localCost d δ * cost d m L ^ n))
  · exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => he i j
  · simp [Ax]
    exact le_of_eq (by ring)

end K3HermanRings.Slicing
end
