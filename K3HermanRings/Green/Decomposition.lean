module

public import K3HermanRings.Green.Potential
import Mathlib.Tactic

/-! # A convergent smooth part and a uniformly convergent potential -/

@[expose] public noncomputable section

namespace K3HermanRings.Green

open Projective Geometry Model Penteract Deck Intersection Pencil Set Filter Calculus MeasureTheory
  K3HermanRings.Lattice Residue Volume Picard
open scoped Topology Real ContDiff

variable {s : Param}

theorem q_equation : 1 + q^2 = 14*q := by
  rw [← roots,q,add_mul,mul_inv_cancel₀ pos.ne',sq]

theorem q2_lt : q^2 < 1 := pow_lt_one₀ q_pos.le q_lt (by decide)

def weight (n : ℕ) := (1 - (q^2)^n) / (1-q^2)

def weightLimit : ℝ := 1 / (1-q^2)

@[simp] theorem weight_zero : weight 0 = 0 := by simp [weight]
@[simp] theorem weight_one : weight 1 = 1 := by simp [weight,(sub_pos.mpr q2_lt).ne']

theorem weight_step (n : ℕ) :
    weight (n+2) = (1+q^2)*weight (n+1) - q^2*weight n := by
  unfold weight
  ring

theorem weight_limit : Tendsto weight atTop (𝓝 weightLimit) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg q) q2_lt
  unfold weightLimit
  have he := (ht.const_sub 1).div_const (1-q^2)
  rw [sub_zero] at he
  exact he

variable (h : Good s) (d : Bool)

def normalized (h : Good s) (d : Bool) (n : ℕ) := q^n • omega h (time d n)

theorem next (n : ℕ) (z : Probe s) :
    omega h (time d (n+2)) z + omega h (time d n) z -
      14 * omega h (time d (n+1)) z = lap (step h (time d (n+1)) ∘ z.j) z.x z.v := by
  have hh := recurrence h (time d (n+1)) z
  cases d
  · rw [add_comm]
    rw [show time false (n+2) = time false (n+1)-1 by simp [time]; omega,
      show time false n = time false (n+1)+1 by simp [time]]
    exact hh
  rw [show time true (n+2) = time true (n+1)+1 by simp [time]; omega,
    show time true n = time true (n+1)-1 by simp [time]]
  exact hh

theorem normalized_step (n : ℕ) (z : Probe s) :
    normalized h d (n+2) z =
      (1+q^2)*normalized h d (n+1) z - q^2*normalized h d n z +
        q^(n+2) * lap (step h (time d (n+1)) ∘ z.j) z.x z.v := by
  simp only [normalized,Pi.smul_apply,smul_eq_mul]
  rw [← next,q_equation]
  ring

theorem potential_step (n : ℕ) (z : Probe s) :
    lap (potential h d (n+2) ∘ z.j) z.x z.v =
      (1+q^2)*lap (potential h d (n+1) ∘ z.j) z.x z.v -
      q^2*lap (potential h d n ∘ z.j) z.x z.v +
      q^(n+2) * lap (step h (time d (n+1)) ∘ z.j) z.x z.v := by
  have h₁ := (smooth_mul (1+q^2) (smooth_potential h d (n+1)))
  have h₂ := (smooth_mul (q^2) (smooth_potential h d n))
  have h₃ := (smooth_mul (q^(n+2)) (smooth_step h (time d (n+1))))
  rw [potential]
  refine (lap_add ((h₁.sub h₂) z.hj z.hx) (h₃ z.hj z.hx) z.v).trans ?_
  rw [← lap_smul,← lap_smul,← lap_smul]
  exact congrArg (· + lap ((q^(n+2) • step h (time d (n+1))) ∘ z.j) z.x z.v)
    (lap_sub (h₁ z.hj z.hx) (h₂ z.hj z.hx) z.v)

theorem decomposition (n : ℕ) (z : Probe s) :
    normalized h d n z =
      (1-weight n) * omega h 0 z + (weight n * q) * omega h (time d 1) z +
      lap (potential h d n ∘ z.j) z.x z.v := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have he : lap (potential h d 0 ∘ z.j) z.x z.v = 0 := lap_const 0 _ _
    simp [he,normalized,show time d 0 = 0 by cases d <;> simp [time]]
  | one =>
    have he : lap (potential h d 1 ∘ z.j) z.x z.v = 0 := lap_const 0 _ _
    simp [he,normalized]
  | more n hn hm =>
    rw [normalized_step,potential_step,hn,hm,weight_step]
    ring

end K3HermanRings.Green
end
