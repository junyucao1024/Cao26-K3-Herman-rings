module

public import K3HermanRings.Phase.Divisor
public import K3HermanRings.Strip.Basic
public import KAM.Fourier.ExponentialDecay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# Solving the discrete cohomological equation on the two-torus

The two width losses pay separately for the cubic multiplier and the
sum over the two-dimensional lattice. The zero mode must vanish.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Herman

open KAM KAM.Fourier
open scoped Real

variable {γ r δ A : ℝ} {a : Phase} {f : Field2}

def average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : CPhase → E) : E :=
  torusAverage (fun x => u (cpx x))

def coeff (f : Field2) (k : Mode) : CPhase := torusCoeffW (fun x => f (cpx x)) k

@[simp] theorem coeff_zero (f : Field2) : coeff f 0 = average f := by
  simp [coeff, average, torusCoeffW, character_zero]

def modes (a : Phase) (f : Field2) (k : Mode) : CPhase := multiplier a k • coeff f k

def loss (γ : ℝ) : ℝ := (1 + 1 / π) ^ 2 * (3 / (Real.exp 1 * (2 * π))) ^ 3 / γ

theorem loss_pos (hγ : 0 < γ) : 0 < loss γ := by unfold loss; positivity

private theorem modes_decay (ha : DC γ a) (hγ : 0 < γ) (hr : 0 < r)
    (hf : Regular r f) (hb : Bound r f A) (hd : 0 < δ) (k : Mode) :
    ‖modes a f k‖ ≤ Real.exp (-(2 * π * (r - δ) * modeSize k)) *
      ((3 / (Real.exp 1 * (2 * π * δ))) ^ 3 / γ * A) := by
  have hA := hb.nonneg hr
  have hpoly := rpow_mul_exp_radius_sub_le (-(2 * π * (r - δ))) (modeSize_nonneg k)
    (by norm_num : (0 : ℝ) ≤ 3) (by positivity : 0 < 2 * π * δ)
  rw [show -(2 * π * (r - δ)) - 2 * π * δ = -(2 * π * r) by ring,
    neg_mul, neg_mul, Real.rpow_ofNat, Real.rpow_ofNat] at hpoly
  have hc : ‖coeff f k‖ ≤ Real.exp (-(2 * π * r * modeSize k)) * A :=
    decay_boundary_radius hr hf.hol hf.per hb k
  rw [modes, norm_smul]
  refine (mul_le_mul (ha.multiplier_le hγ k) hc (norm_nonneg _) (by
    have := modeSize_nonneg k
    positivity)).trans ?_
  calc
    _ = modeSize k ^ 3 * Real.exp (-(2 * π * r * modeSize k)) * (A / γ) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hpoly (by positivity : 0 ≤ A / γ)).trans_eq (by ring)

private theorem combined_loss (hγ : 0 < γ) (hd : 0 < δ) (hd1 : δ ≤ 1) (hA : 0 ≤ A) :
    (Real.cosh (π * δ) / Real.sinh (π * δ)) ^ 2 *
      ((3 / (Real.exp 1 * (2 * π * δ))) ^ 3 / γ * A) ≤ loss γ * A / δ ^ 5 := by
  have hh := cosh_div_sinh_half_le (by positivity : 0 < 2 * π * δ)
  rw [show 2 * π * δ / 2 = π * δ by ring] at hh
  have he : 1 + 2 / (2 * π * δ) ≤ (1 + 1 / π) / δ := by
    field_simp
    nlinarith [Real.pi_pos]
  have hn := (Real.sinh_pos_iff.mpr (by positivity : 0 < π * δ))
  have hn' := Real.cosh_pos (π * δ)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hh.trans he) 2)
    (by positivity : 0 ≤ (3 / (Real.exp 1 * (2 * π * δ))) ^ 3 / γ * A)).trans_eq ?_
  unfold loss
  ring

private theorem modes_eq (ha : DC γ a) (hγ : 0 < γ) (hm : average f = 0)
    (k : Mode) (z : CPhase) :
    character k (z + cpx a) • modes a f k - character k z • modes a f k =
      character k z • coeff f k := by
  by_cases hk : k = 0
  · simp [hk, modes, hm]
  rw [← sub_smul, character_add, ← mul_sub_one, modes, smul_smul, multiplier,
    mul_assoc, mul_inv_cancel₀ (ha.nonresonant hγ k hk), mul_one]

/-- Discrete inverse on a zero-average right hand side. -/
theorem cohomology (ha : DC γ a) (hγ : 0 < γ)
    (hf : Regular r f) (hb : Bound r f A) (hm : average f = 0)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hr : 2 * δ < r) :
    ∃ v : Field2, Regular (r - 2 * δ) v ∧ Bound (r - 2 * δ) v (loss γ * A / δ ^ 5) ∧
      ∀ z ∈ Strip (r - 2 * δ), v (z + cpx a) - v z = f z := by
  have hr0 : 0 < r := by linarith
  obtain ⟨hs,hb'⟩ := summableWeighted_of_decay_vec hd (modes_decay ha hγ hr0 hf hb hd)
  rw [show r - δ - δ = r - 2 * δ by ring] at hs hb'
  refine ⟨fourierSumVec (modes a f), ⟨differentiableOn_fourierSumVec hs,
    fun i z _ => fourierSumVec_add_single _ z i⟩, fun z hz =>
    (norm_fourierSumVec_le hs hz).trans (hb'.trans (combined_loss hγ hd hd1 (hb.nonneg hr0))), ?_⟩
  intro z hz
  refine Eq.trans ?_ (eq_fourierSumVec_torusCoeffW hr0 hf.hol hf.per hb
    (strip_mono (by linarith : r - 2 * δ ≤ r) hz)).symm
  unfold fourierSumVec
  rw [← (summable_character_smul hs (strip_rot hz a)).tsum_sub (summable_character_smul hs hz)]
  exact tsum_congr (fun k => modes_eq ha hγ hm k z)

end K3HermanRings.Herman
end
