module

public import K3HermanRings.Green.Recurrence
import Mathlib.Tactic

/-! # Uniform convergence of the two families of potentials -/

@[expose] public noncomputable section

namespace K3HermanRings.Green

open Projective Geometry Model Penteract Deck Intersection Pencil Set Filter Calculus MeasureTheory
  K3HermanRings.Lattice Residue Volume Picard
open scoped Topology Real ContDiff

variable {s : Param}

def q := growth⁻¹
theorem q_pos : 0 < q := inv_pos.mpr pos
theorem q_lt : q < 1 := inv_lt_one_of_one_lt₀ large
theorem q_small : 2 * q ≤ 1 := by
  rw [q,← div_eq_mul_inv,div_le_iff₀ pos,growth]
  linarith [Real.sqrt_nonneg 3]

def time (d : Bool) (n : ℕ) : ℤ := if d then n else -(n:ℤ)

variable (h : Good s) (d : Bool)

/-- The forcing from the second difference has size q^(n+2). -/
def potential (h : Good s) (d : Bool) : ℕ → Surface s → ℝ
  | 0 => 0
  | 1 => 0
  | n+2 => (1 + q^2) • potential h d (n+1) - q^2 • potential h d n +
    q^(n+2) • step h (time d (n+1))

theorem smooth_mul {F : Surface s → ℝ} (c : ℝ) (hf : Smooth F) : Smooth (c • F) :=
  fun _ _ hj _ hx => (hf hj hx).const_smul c

theorem smooth_potential (n : ℕ) : Smooth (potential h d n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact Smooth.const 0
  | one => exact Smooth.const 0
  | more n hn hm =>
    rw [potential]
    exact ((smooth_mul _ hm).sub (smooth_mul _ hn)).add (smooth_mul _ (smooth_step h _))

theorem increment {C : ℝ} (hc : 0 ≤ C) (hb : ∀ n p, |step h n p| ≤ C) (n : ℕ) (p : Surface s) :
    |potential h d (n+1) p - potential h d n p| ≤ C * q^n := by
  have hp := q_pos
  induction n with
  | zero => simpa [potential] using hc
  | succ n ih =>
    have he : potential h d (n+1+1) p - potential h d (n+1) p =
        q^2 * (potential h d (n+1) p - potential h d n p) +
        q^(n+2) * step h (time d (n+1)) p := by
      rw [potential]
      simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (pow_pos hp 2),abs_of_pos (pow_pos hp (n+2))]
    refine (add_le_add (mul_le_mul_of_nonneg_left ih (by positivity))
      (mul_le_mul_of_nonneg_left (hb _ _) (by positivity))).trans ?_
    calc
      _ = C * q^(n+1) * (2*q) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) q_small

def potentialC (n : ℕ) : C(Surface s,ℝ) :=
  ⟨potential h d n,(smooth_potential h d n).cont h⟩

theorem potential_cauchy : CauchySeq (potentialC h d) := by
  obtain ⟨C,hc,hb⟩ := bound_step h
  apply cauchySeq_of_le_geometric q C q_lt
  intro n
  apply (ContinuousMap.dist_le (mul_nonneg hc (pow_nonneg q_pos.le n))).mpr
  intro p
  rw [dist_comm,Real.dist_eq]
  exact increment h d hc hb n p

def limit (h : Good s) (d : Bool) := (cauchySeq_tendsto_of_complete (potential_cauchy h d)).choose

theorem potential_limit : Tendsto (potentialC h d) atTop (𝓝 (limit h d)) :=
  (cauchySeq_tendsto_of_complete (potential_cauchy h d)).choose_spec

theorem uniform : TendstoUniformly (potential h d) (limit h d) atTop :=
  ContinuousMap.tendsto_iff_tendstoUniformly.mp (potential_limit h d)

end K3HermanRings.Green
end
