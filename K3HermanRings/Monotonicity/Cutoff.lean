module

public import K3HermanRings.Calculus.Levi
import Mathlib.Tactic

/-!
# A regularized radial test function

Squaring the radius variable in the numerator keeps the negative
error uniformly bounded as the inner regularization goes to zero.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Monotonicity

open Filter Set
open scoped Topology ContDiff

def ramp (t : ℝ) := (max t 0)^2

theorem ramp_deriv (t : ℝ) : HasDerivAt ramp (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with h|rfl|h
  · rw [max_eq_right h.le,mul_zero]
    exact (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
      ((gt_mem_nhds h).mono fun _ hx => by simp [ramp,max_eq_right (le_of_lt hx)])
  · rw [max_self,mul_zero,hasDerivAt_iff_tendsto_slope_zero]
    have hh : Continuous (fun x : ℝ => max x 0) := by fun_prop
    refine (show Tendsto (fun x : ℝ => max x 0) (𝓝[≠] 0) (𝓝 0) by
      simpa using (hh.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards with x
    simp only [ramp,smul_eq_mul,zero_add,max_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,sub_zero]
    rcases le_or_gt x 0 with hx|hx
    · simp [max_eq_right hx]
    · rw [max_eq_left hx.le,sq,← mul_assoc,inv_mul_cancel₀ hx.ne',one_mul]
  · rw [max_eq_left h.le]
    have ht : HasDerivAt (fun x : ℝ => x^2) (2*t) t := by
      simpa using (hasDerivAt_id' t).fun_pow 2
    exact ht.congr_of_eventuallyEq
      ((lt_mem_nhds h).mono fun _ hx => by simp [ramp,max_eq_left (le_of_lt hx)])

theorem ramp_smooth : ContDiff ℝ 1 ramp := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (ramp_deriv t).differentiableAt,?_⟩
  rw [show deriv ramp = fun t => 2 * max t 0 from funext fun t => (ramp_deriv t).deriv]
  fun_prop

def cutoff (R b t : ℝ) := ramp (R^2 - t^2) / (t+b)^2
def rate (R b t : ℝ) :=
  -(4 * t * (R^2 - t^2) / (t+b)^2 + 2 * (R^2 - t^2)^2 / (t+b)^3)
def kernel (R b t : ℝ) := b * (R^2 - t^2)^2 / (t+b)^3

variable {R b t : ℝ}

theorem cutoff_smooth (R : ℝ) (hb : 0 < b) (ht : 0 ≤ t) :
    ContDiffAt ℝ 1 (cutoff R b) t :=
  (ramp_smooth.contDiffAt.comp t (contDiffAt_const.sub (contDiffAt_id.pow 2))).div
    ((contDiffAt_id.add contDiffAt_const).pow 2) (by change (t+b)^2 ≠ 0; positivity)

theorem cutoff_off (b : ℝ) (hr : 0 ≤ R) (ht : R ≤ t) : cutoff R b t = 0 := by
  simp [cutoff,ramp,max_eq_right (sub_nonpos.mpr (pow_le_pow_left₀ hr ht 2))]

theorem cutoff_rate (hb : 0 < b) (ht : 0 ≤ t) (hr : t ≤ R) :
    HasDerivAt (cutoff R b) (rate R b t) t := by
  have hd := ((ramp_deriv _).comp t (((hasDerivAt_id' t).fun_pow 2).const_sub (R^2))).fun_div
    (((hasDerivAt_id' t).add_const b).fun_pow 2) (by dsimp; positivity)
  convert hd using 1
  · rfl
  simp [Function.comp_apply,ramp,rate,max_eq_left (sub_nonneg.mpr (pow_le_pow_left₀ ht hr 2))]
  field_simp
  ring

theorem rate_nonpos (hb : 0 < b) (ht : 0 ≤ t) (hr : t ≤ R) : rate R b t ≤ 0 := by
  have ha := sub_nonneg.mpr (pow_le_pow_left₀ ht hr 2)
  rw [rate,neg_nonpos]
  positivity

theorem kernel_nn (R : ℝ) (hb : 0 < b) (ht : 0 ≤ t) : 0 ≤ kernel R b t := by
  unfold kernel
  positivity

theorem cutoff_error (hb : 0 < b) (ht : 0 ≤ t) (hr : t ≤ R) :
    kernel R b t - 2 * R^2 ≤ cutoff R b t + rate R b t * (t/2) := by
  have ha := sub_nonneg.mpr (pow_le_pow_left₀ ht hr 2)
  have he : cutoff R b t + rate R b t * (t/2) =
      kernel R b t - 2 * ((R^2 - t^2) * t^2 / (t+b)^2) := by
    rw [cutoff,ramp,max_eq_left ha,rate,kernel]
    field_simp
    ring
  rw [he]
  gcongr
  rw [div_le_iff₀ (by positivity)]
  exact mul_le_mul (sub_le_self _ (sq_nonneg _))
    (pow_le_pow_left₀ ht (le_add_of_nonneg_right hb.le) 2) (sq_nonneg _) (sq_nonneg _)

theorem kernel_bound (hb : 0 < b) (ht : 0 ≤ t) (htb : t ≤ b) (hbR : 2*b ≤ R) :
    R^4 / (32 * b^2) ≤ kernel R b t := by
  have hr : 0 ≤ R := by linarith
  have hs : R^2 / 2 ≤ R^2 - t^2 := by nlinarith [sq_nonneg t]
  rw [kernel]
  calc
    _ = b * (R^2 / 2)^2 / (2*b)^3 := by field_simp; ring
    _ ≤ _ := by gcongr; linarith

end K3HermanRings.Monotonicity
end
