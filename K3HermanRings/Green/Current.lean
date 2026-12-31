module

public import K3HermanRings.Green.Global
import Mathlib.Tactic

/-! # Local distributional limits of the two normalized pullbacks -/

@[expose] public noncomputable section

namespace K3HermanRings.Green

open Projective Geometry Model Penteract Deck Intersection Pencil Set Filter Calculus MeasureTheory
  K3HermanRings.Lattice Residue Volume Picard
open scoped Topology Real ContDiff

variable {s : Param}

/-- A C² test in a fixed tangent direction, supported on a compact set.
Constant directions suffice by polarization in every chart. -/
structure Test (s : Param) where
  U : Set CPhase
  j : CPhase → Surface s
  hj : Chart U j
  K : Set CPhase
  hk : IsCompact K
  sub : K ⊆ U
  φ : Potential
  cd : ∀ x ∈ K, ContDiffAt ℝ 2 φ x
  zero : ∀ x ∈ U \ K, φ x = 0
  v : CPhase

variable (h : Good s)

def densityAt (h : Good s) (n : ℤ) (j : CPhase → Surface s) (v x : CPhase) : ℝ :=
  ∑ i, (shift h n (H s i)).normSq j x v

theorem density_probe (n : ℤ) (z : Probe s) : omega h n z = densityAt h n z.j z.v z.x :=
  Finset.sum_apply _ _ _

namespace Test

variable (r : Test s) (d : Bool)

def value (n : ℤ) := ∫ x in r.K, r.φ x * densityAt h n r.j r.v x

def approximant (d : Bool) (n : ℕ) := q^n * r.value h (time d n)

/-- Evaluation using the continuous potential and the smooth part. -/
def green (d : Bool) :=
  (1-weightLimit) * r.value h 0 + (weightLimit*q) * r.value h (time d 1) +
  ∫ x in r.K, limit h d (r.j x) * lap r.φ x r.v

theorem continuous_density (n : ℤ) :
    ContinuousOn (fun x => r.φ x * densityAt h n r.j r.v x) r.K := by
  have hc (i : Ax) :
      ContinuousOn (fun x => (shift h n (H s i)).normSq r.j x r.v) r.K :=
    fun x hx => ((shift h n (H s i)).form.cont r.hj (r.sub hx)
      (continuousAt_const (y := r.v))).continuousWithinAt
  exact ContinuousOn.mul (fun x hx => (r.cd x hx).continuousAt.continuousWithinAt)
    (continuousOn_finsetSum _ (fun i _ => hc i))

theorem integral_potential (n : ℕ) :
    r.approximant h d n =
      (1-weight n) * r.value h 0 + (weight n*q) * r.value h (time d 1) +
        ∫ x in r.K, potential h d n (r.j x) * lap r.φ x r.v := by
  have ht := compact_exchange (G := potential h d n ∘ r.j) r.v r.hk r.hj.domain r.sub r.cd
    (fun x hx => smooth_potential h d n r.hj (r.sub hx)) r.zero
  change (∫ x in r.K, potential h d n (r.j x) * lap r.φ x r.v) = _ at ht
  have hi (m : ℤ) := (r.continuous_density h m).integrableOn_compact (μ := volume) r.hk
  have hk : IntegrableOn (fun x => r.φ x * lap (potential h d n ∘ r.j) x r.v) r.K volume :=
    ContinuousOn.integrableOn_compact r.hk (fun x hx => ((r.cd x hx).continuousAt.mul
      (lap_cont (smooth_potential h d n r.hj (r.sub hx)) continuousAt_const)).continuousWithinAt)
  have ht' : IntegrableOn (fun x => (1-weight n) * (r.φ x * densityAt h 0 r.j r.v x) +
      (weight n*q) * (r.φ x * densityAt h (time d 1) r.j r.v x)) r.K volume :=
    ((hi 0).const_mul (1-weight n)).add ((hi _).const_mul (weight n*q))
  rw [ht,approximant,value,value,value,← integral_const_mul,← integral_const_mul,
    ← integral_const_mul,← integral_add ((hi _).const_mul _) ((hi _).const_mul _),
    ← integral_add ht' hk]
  refine setIntegral_congr_fun r.hk.measurableSet fun x hx => ?_
  have he := decomposition h d n ⟨_,_,x,r.v,r.hj,r.sub hx⟩
  simp only [normalized,Pi.smul_apply,smul_eq_mul,density_probe] at he
  linear_combination r.φ x * he

theorem weak : Tendsto (r.approximant h d) atTop (𝓝 (r.green h d)) := by
  simp_rw [funext (r.integral_potential h d)]
  apply (((weight_limit.const_sub 1).mul_const _).add
    ((weight_limit.mul_const q).mul_const _)).add
  obtain ⟨C,hC⟩ := (potential_limit h d).norm.bddAbove_range
  have hl : ContinuousOn (fun x => lap r.φ x r.v) r.K :=
    fun x hx => (lap_cont (r.cd x hx) continuousAt_const).continuousWithinAt
  apply tendsto_integral_of_dominated_convergence (fun x => C * ‖lap r.φ x r.v‖)
  · intro n
    exact ((((potentialC h d n).continuous.comp_continuousOn
      (r.hj.continuousOn.mono r.sub))).mul hl).aestronglyMeasurable r.hk.measurableSet
  · exact (hl.integrableOn_compact r.hk).norm.const_mul _
  · intro n
    exact Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (((potentialC h d n).norm_coe_le_norm _).trans (hC (mem_range_self _))) (norm_nonneg _)
  exact Eventually.of_forall fun x => ((uniform h d).tendsto_at _).mul_const _

end Test

end K3HermanRings.Green
end
