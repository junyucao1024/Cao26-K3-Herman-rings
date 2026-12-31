module

public import K3HermanRings.Green.Fatou
import Mathlib.Tactic

/-! # The Green currents vanish on the entire Fatou set -/

@[expose] public noncomputable section

namespace K3HermanRings.Green

open Projective Geometry Model Penteract Deck Intersection Pencil Set Filter Calculus MeasureTheory
  K3HermanRings.Lattice Residue Volume Picard
open scoped Topology Real ContDiff

variable {s : Param}

variable (h : Good s) {U K : Set CPhase} {j : CPhase → Surface s} {x : CPhase}

theorem norm_pos (P : Pencil s) (hj : HolAt j x) (v : CPhase) : 0 ≤ P.normSq j x v := by
  rw [P.norm_eq hj (digit_ne _)]
  exact mul_nonneg (density_pos _).le (sq_nonneg _)

theorem density_pos' (h : Good s) (n : ℤ) (hj : HolAt j x) (v : CPhase) :
    0 ≤ densityAt h n j v x :=
  Finset.sum_nonneg fun _ _ => norm_pos _ hj _

theorem density_bound (hj : Chart U j) (hk : IsCompact K) (hs : K ⊆ U)
    (hp : MapsTo j K (fatou (T h))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (v : CPhase) (x : CPhase), x ∈ K →
      ‖densityAt h n j v x‖ ≤ C * ‖v‖^2 := by
  choose c hc he using fun i : Ax => compact_slope h (H s i) hj hk hs hp
  refine ⟨∑ i, c i,Finset.sum_nonneg fun i _ => hc i,fun n v x hx => ?_⟩
  rw [Real.norm_of_nonneg (density_pos' h n (hj.analytic _ (hs hx)) v),Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => he i x hx n v

theorem uniform_zero (hj : Chart U j) (hk : IsCompact K) (hs : K ⊆ U)
    (hp : MapsTo j K (fatou (T h))) (d : Bool) (v : CPhase) :
    TendstoUniformlyOn (fun n x => q^n * densityAt h (time d n) j v x)
      (fun _ => 0) atTop K := by
  obtain ⟨C,_,hc⟩ := density_bound h hj hk hs hp
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one q_pos.le q_lt).mul_const (C * ‖v‖^2)
  rw [zero_mul] at ht
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn x hx
  rw [dist_zero_left,norm_mul,Real.norm_of_nonneg (pow_nonneg q_pos.le n)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hc _ v x hx) (pow_nonneg q_pos.le n)) hn

namespace Test

variable (r : Test s) (d : Bool)

theorem positive (hp : ∀ x ∈ r.K, 0 ≤ r.φ x) : 0 ≤ r.green h d := by
  apply ge_of_tendsto' (r.weak h d)
  exact fun n => mul_nonneg (pow_nonneg q_pos.le _) (setIntegral_nonneg r.hk.measurableSet
    (fun x hx => mul_nonneg (hp x hx) (density_pos' h _ (r.hj.analytic _ (r.sub hx)) _)))

theorem vanishes (hp : MapsTo r.j r.K (fatou (T h))) : r.green h d = 0 := by
  obtain ⟨C,_,hc⟩ := density_bound h r.hj r.hk r.sub hp
  have ht : Tendsto (r.approximant h d) atTop (𝓝 0) := by
    have hi : ContinuousOn r.φ r.K := fun _ hx => (r.cd _ hx).continuousAt.continuousWithinAt
    let b := fun x => ‖r.φ x‖ * (C * ‖r.v‖^2)
    have hb : IntegrableOn b r.K volume :=
      (hi.norm.mul continuousOn_const).integrableOn_compact r.hk
    have he := (tendsto_pow_atTop_nhds_zero_of_lt_one q_pos.le q_lt).mul_const (∫ x in r.K, b x)
    rw [zero_mul] at he
    refine squeeze_zero_norm (fun n => ?_) he
    rw [approximant,norm_mul,Real.norm_of_nonneg (pow_nonneg q_pos.le _)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg q_pos.le _)
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_ae ((r.continuous_density h _).integrableOn_compact r.hk).norm hb ?_)
    filter_upwards [ae_restrict_mem r.hk.measurableSet] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hc _ _ _ hx) (norm_nonneg _)
  exact tendsto_nhds_unique (r.weak h d) ht

end Test

end K3HermanRings.Green
end
