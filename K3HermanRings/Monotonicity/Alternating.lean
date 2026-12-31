module

public import K3HermanRings.Calculus.FubiniStudy
import Mathlib.Tactic

/-!
# A contraction estimate for alternating matrices

The remainder is the squared norm of an exterior product. Keeping
the factor two is essential for monotonicity in complex dimension two.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Monotonicity

open Complex ComplexConjugate

variable {ι : Type} [Fintype ι]

theorem cycle (F : ι → ι → ι → ℝ) :
    ∑ i, ∑ j, ∑ k, F j k i = ∑ i, ∑ j, ∑ k, F i j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem cycle_nonneg (F : ι → ι → ι → ℝ)
    (hf : ∀ i j k, 0 ≤ F i j k + F j k i + F k i j) :
    0 ≤ ∑ i, ∑ j, ∑ k, F i j k := by
  have h : 0 ≤ ∑ i, ∑ j, ∑ k, (F i j k + F j k i + F k i j) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => hf _ _ _
  simp only [Finset.sum_add_distrib] at h
  rw [cycle F,cycle (fun i j k => F j k i),cycle F] at h
  linarith

theorem tri (a b c : ℂ) :
    0 ≤ ‖a‖^2 + 2 * (a * conj b).re + (‖b‖^2 + 2 * (b * conj c).re) +
      (‖c‖^2 + 2 * (c * conj a).re) := by
  have h := sq_nonneg ‖a + b + c‖
  simp only [Complex.sq_norm,normSq_add,add_mul,add_re,mul_re,conj_re,conj_im] at *
  linarith

theorem sum_rule (u : ι → ℂ) :
    ∑ i, ∑ j, (u j * conj (u i)).re = ‖∑ j, u j‖^2 := by
  have h := congrArg re (mul_conj' (∑ j, u j))
  simpa only [map_sum,Finset.mul_sum,Finset.sum_mul,re_sum,← ofReal_pow,ofReal_re] using h

theorem alternating (z : ι → ℂ) (J : ι → ι → ℂ) (hj : ∀ i j, J i j = -J j i) :
    2 * ∑ k, ‖∑ i, conj (z i) * J i k‖^2 ≤
      (∑ i, ‖z i‖^2) * ∑ k, ∑ j, ‖J j k‖^2 := by
  let F i j k := ‖z i * J j k‖^2 + 2 * (z i * J j k * conj (z j * J k i)).re
  have ht : 0 ≤ ∑ k, ∑ i, ∑ j, F i j k :=
    cycle_nonneg (fun k i j => F i j k)
      fun k i j => tri (z i * J j k) (z j * J k i) (z k * J i j)
  have he (i j k) : F i j k = ‖z i‖^2 * ‖J j k‖^2 -
      2 * ((conj (z j) * J j k) * conj (conj (z i) * J i k)).re := by
    have hc : z i * J j k * conj (z j * J k i) =
        -((conj (z j) * J j k) * conj (conj (z i) * J i k)) := by
      rw [hj k i]
      simp
      ring
    unfold F
    rw [hc,neg_re,norm_mul,mul_pow]
    ring
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,sum_rule] at ht
  exact sub_nonneg.mp ht

end K3HermanRings.Monotonicity
end
