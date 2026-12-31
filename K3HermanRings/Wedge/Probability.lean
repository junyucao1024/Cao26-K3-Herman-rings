module

public import K3HermanRings.Wedge.Joint
import Mathlib.Tactic

/-! # The normalized products as translates of the degree laws -/

@[expose] public noncomputable section

namespace K3HermanRings.Wedge

open Projective Geometry Model Penteract Deck Intersection Pencil Set Filter MeasureTheory
  K3HermanRings.Lattice Volume Green K3HermanRings.Maximal
open scoped Topology Real ContDiff

variable {s : Param}

variable (h : Good s) (n m : ℕ) (A : C(Surface s,ℝ))

def total (h : Good s) (n : ℕ) := q^n * degree h n

theorem total_pos : 0 < total h n := mul_pos (pow_pos q_pos _) (total_positive h n)

theorem formula : total h n = 12 * π^2 * (1 + (q^2)^n) := by
  rw [total,degree_formula,mul_left_comm,mul_add,q,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ pos.ne'),
    pow_right_comm,inv_pow,sq (growth^n)⁻¹]

theorem total_limit : Tendsto (total h) atTop (𝓝 (12*π^2)) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg q) q2_lt
  simpa [funext (formula h)] using (ht.const_add 1).const_mul (12*π^2)

def sample (h : Good s) (n m : ℕ) (A : C(Surface s,ℝ)) :=
  ∫ p, A ((T h)^[m] p) ∂laws h (n+m)

theorem sample_integral : sample h n m A = pair h true n m A / total h (n+m) := by
  rw [sample,laws,integral_withDensity_eq_integral_toReal_smul
    ((continuous_energy h _).div_const _).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),pair,
    ← (volume_preserving h (m:ℤ)).integral_comp (T h ^ (m:ℤ)).measurableEmbedding
      (fun p => A p * density h true n m p),← integral_div]
  apply integral_congr_ae
  filter_upwards with p
  rw [ENNReal.toReal_ofReal (div_nonneg (energy_nonneg h _ _) (total_positive h _).le),
    orbit,← Homeomorph.mul_apply,← zpow_add,neg_add_cancel,zpow_zero,Homeomorph.one_apply,
    total,iterate_nat,smul_eq_mul]
  have := pow_pos q_pos (n+m)
  have := total_positive h (n+m)
  field_simp

theorem sample_bound : |sample h n m A| ≤ ‖A‖ := by
  apply abs_integral_le_integral_abs.trans
  refine (integral_mono (μ := laws h (n+m))
    (f := fun p => |A ((T h)^[m] p)|)
    ((A.continuous.comp ((T h).continuous.iterate m)).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (integrable_const ‖A‖) (fun _ => A.norm_coe_le_norm _)).trans ?_
  simp

theorem sample_limit :
    ∃ L, Tendsto (fun j : ℕ × ℕ => sample h j.1 j.2 A) atTop (𝓝 L) := by
  obtain ⟨L,hL⟩ := joint h A true
  exact ⟨_,(hL.div ((total_limit h).comp (fst_top.atTop_add_atTop snd_top))
    (by positivity)).congr (fun j => (sample_integral h j.1 j.2 A).symm)⟩

end K3HermanRings.Wedge
end
