module

public import K3HermanRings.Wedge.Identification
import Mathlib.Tactic

/-! # Exponential decay on compact parts of the Fatou set against arbitrary pencils -/

@[expose] public noncomputable section

namespace K3HermanRings.Wedge

open Projective Geometry Model Penteract Deck Intersection Pencil Set Filter MeasureTheory
  K3HermanRings.Lattice Volume Green K3HermanRings.Maximal
open scoped Topology Real ContDiff

variable {s : Param}

open Metric

variable (h : Good s) {U K : Set CPhase} {j : CPhase → Surface s}

theorem unit_bound (hj : Chart U j) (hk : IsCompact K) (hs : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ v, ‖v‖^2 ≤ C * densityAt h 0 j v x := by
  have hu : ContinuousOn (fun z : CPhase × CPhase => (densityAt h 0 j z.2 z.1)⁻¹)
      (K ×ˢ sphere 0 1) := by
    rintro ⟨x,v⟩ ⟨hx,hv⟩
    have hn : v ≠ 0 := by rintro rfl; simp at hv
    exact ((joint_density h hj (hs hx) v).inv₀ (definite h hj (hs hx) hn).ne').continuousWithinAt
  obtain ⟨C,hc⟩ := (hk.prod (isCompact_sphere _ _)).exists_bound_of_continuousOn hu
  refine ⟨max C 0,le_max_right _ _,fun x hx v => ?_⟩
  by_cases hv : v = 0
  · rw [hv,norm_zero,sq,zero_mul]
    exact mul_nonneg (le_max_right _ _) (density_pos' h _ (hj.analytic _ (hs hx)) _)
  have hn := norm_pos_iff.mpr hv
  let c : ℂ := (‖v‖ : ℂ)⁻¹
  have hm : c • v ∈ sphere 0 1 := by simp [c,norm_smul,hn.ne']
  have he := (hc (x,c • v) ⟨hx,hm⟩).trans (le_max_left C 0)
  change ‖(densityAt h 0 j (c • v) x)⁻¹‖ ≤ max C 0 at he
  have hd := definite h hj (hs hx) hv
  rw [scale_density h hj (hs hx),show ‖c‖ = ‖v‖⁻¹ by simp [c],inv_pow,← div_eq_inv_mul,
    inv_div,Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hd.le),div_le_iff₀ hd] at he
  exact he

theorem uniform_bound (hj : Chart U j) (hk : IsCompact K) (hs : K ⊆ U)
    (hp : MapsTo j K (fatou (T h))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ n m, density h true n m (j x) ≤
      q^n * C * density h true 0 m (j x) := by
  obtain ⟨B,hb,he⟩ := density_bound h hj hk hs hp
  obtain ⟨D,hd,hi⟩ := unit_bound h hj hk hs
  refine ⟨B*D,mul_nonneg hb hd,fun x hx n m => ?_⟩
  rw [density,density,mul_left_comm _ (q^m),Finset.mul_sum _ _ (q^n * (B*D))]
  apply mul_le_mul_of_nonneg_left _ (pow_pos q_pos _).le
  apply Finset.sum_le_sum
  intro a _
  generalize shift h _ (H s a) = P
  have hu := digit_ne (P (j x))
  apply le_of_mul_le_mul_left _ (sq_pos h hj (hs hx))
  rw [mul_left_comm _ (q^n * (B*D)),probe h true n P hj (hs hx) hu,base,
    trace_chart h P hj (hs hx) _ hu,mul_left_comm (q^n * (B*D))]
  apply mul_le_mul_of_nonneg_left _ (Calculus.density_pos _).le
  simp only [Green.normalized,Pi.smul_apply,smul_eq_mul,density_probe,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_pos q_pos _).le
  exact (Real.le_norm_self _).trans ((he _ _ x hx).trans
    (mul_le_mul_of_nonneg_left (hi x hx _) hb))

end K3HermanRings.Wedge
end
