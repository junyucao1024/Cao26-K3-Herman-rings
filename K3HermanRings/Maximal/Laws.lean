module

public import K3HermanRings.Slicing.Entropy
import Mathlib.Tactic

/-!
# Probability laws from normalized mixed degrees

The same measures at all scales allow us to produce a maximizer,
without assuming uniqueness or upper semicontinuity of metric entropy.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Maximal

open Set Filter MeasureTheory Projective Intersection Pencil
  Penteract Deck K3HermanRings.Lattice Orbit Dynamics Reparam Slicing
open scoped Topology Real ENNReal

variable {s : Param} (h : Good s)

def energy (h : Good s) (N : ℕ) (p : Surface s) : ℝ :=
  ∑ j : Ax, ∑ i : Ax, mixed h (H s j) (shift h N (H s i)) p

theorem continuous_energy (N : ℕ) : Continuous (energy h N) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => mixed_cont _ _ _

theorem energy_nonneg (N) (p) : 0 ≤ energy h N p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mixed_nonneg _ _ _ _

theorem energy_integral (N) (E : Set (Surface s)) :
    ∫ p in E, energy h N p ∂Volume.area h =
      ∑ j : Ax, ∑ i : Ax, ∫ p in E, mixed h (H s j) (shift h N (H s i)) p ∂Volume.area h := by
  unfold energy
  rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _ fun _ _ =>
    (mixed_integrable _ _ _).integrableOn)]
  exact Finset.sum_congr rfl fun _ _ =>
    integral_finsetSum _ fun _ _ => (mixed_integrable _ _ _).integrableOn

theorem energy_total (N) : ∫ p, energy h N p ∂Volume.area h = degree h N := by
  rw [← setIntegral_univ,energy_integral]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [setIntegral_univ,← mass_eq,mass_symm]
  rfl

theorem total_positive (N) : 0 < degree h N := by
  have := pos
  exact lt_of_lt_of_le (by positivity) (degree_pos h N)

def laws (h : Good s) (N : ℕ) :=
  (Volume.area h).withDensity (fun p => ENNReal.ofReal (energy h N p / degree h N))

theorem laws_apply (N) (E : Set (Surface s)) :
    laws h N E = ENNReal.ofReal ((∫ p in E, energy h N p ∂Volume.area h) / degree h N) := by
  have hi : Integrable (energy h N) (Volume.area h) :=
    (continuous_energy h _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [laws,withDensity_apply',← ofReal_integral_eq_lintegral_ofReal
    (hi.integrableOn.div_const _) (Eventually.of_forall fun p =>
      div_nonneg (energy_nonneg h N p) (total_positive h N).le),integral_div]

instance normalized (N) : IsProbabilityMeasure (laws h N) where
  measure_univ := by
    rw [laws_apply,setIntegral_univ,energy_total,div_self (total_positive h N).ne',ENNReal.ofReal_one]

theorem laws_real (N) (E : Set (Surface s)) :
    (laws h N).real E = (∫ p in E, energy h N p ∂Volume.area h) / degree h N := by
  rw [measureReal_def,laws_apply,ENNReal.toReal_ofReal
    (div_nonneg (integral_nonneg (energy_nonneg h N)) (total_positive h N).le)]

theorem small_balls {L δ ε : ℝ} {d m : ℕ} (blk : Block (T h) L d m δ ε) :
    ∃ C > (0:ℝ), ∃ η > 0, ∀ (n : ℕ) (p : Surface s),
      (laws h (d*m*n)).real (bowen (T h) η (d*m*n+1) p) ≤
        C / (growth^(d*m) / cost d m L)^n := by
  obtain ⟨η,hη,he⟩ := bowen_mass blk
  have ha := localCost_pos d blk.scale
  refine ⟨16 * localCost d δ / (12*π^2),by positivity,η,hη,?_⟩
  intro n p
  rw [laws_real,energy_integral]
  have hh := pos
  have hc := cost_pos blk.bound.large d m
  calc
    _ ≤ (∑ _ : Ax, ∑ _ : Ax, localCost d δ * cost d m L ^ n) / (12*π^2 * growth^(d*m*n)) := by
      refine div_le_div₀ (by positivity) ?_ (by positivity) (degree_pos h _)
      exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => he _ _ j i
    _ = _ := by
      simp only [Ax,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_ofNat,div_pow,← pow_mul]
      field_simp
      ring

end K3HermanRings.Maximal
end
