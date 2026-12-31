module

public import K3HermanRings.Herman.Cohomology
import Mathlib.Tactic

/-!
# Width and error budgets

One step spends four widths. The next width is half the current one.
The power twelve covers two losses of five and two Cauchy derivatives.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Herman

def width (ρ δ : ℝ) : ℝ := ρ / 2 + 8 * δ

def rate (γ : ℝ) : ℝ := 10 * loss γ

def cost (γ : ℝ) : ℝ := 1 + rate γ + 2 * rate γ ^ 2

def budget (γ δ : ℝ) : ℝ := δ ^ 12 / (4096 * cost γ)

def amplitude (γ δ : ℝ) : ℝ := loss γ * (10 * budget γ δ) / δ ^ 5

variable {γ δ ρ : ℝ}

theorem rate_pos (hg : 0 < γ) : 0 < rate γ := mul_pos (by norm_num) (loss_pos hg)

theorem cost_ge (γ : ℝ) : 1 + rate γ ≤ cost γ := by
  unfold cost
  exact le_add_of_nonneg_right (by positivity)

theorem cost_pos (hg : 0 < γ) : 0 < cost γ :=
  (add_pos zero_lt_one (rate_pos hg)).trans_le (cost_ge γ)

theorem budget_pos (hg : 0 < γ) (hd : 0 < δ) : 0 < budget γ δ :=
  div_pos (by positivity) (mul_pos (by norm_num) (cost_pos hg))

theorem amplitude_pos (hg : 0 < γ) (hd : 0 < δ) : 0 < amplitude γ δ := by
  have := budget_pos hg hd
  have := loss_pos hg
  unfold amplitude
  positivity

theorem budget_le (hg : 0 < γ) (hd : 0 < δ) (h1 : δ ≤ 1) : 4 * budget γ δ ≤ δ := by
  have hc : 1 ≤ cost γ := by linarith [cost_ge γ, rate_pos hg]
  unfold budget
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  have h12 : δ ^ 12 ≤ δ ^ 1 := pow_le_pow_of_le_one hd.le h1 (by decide)
  rw [pow_one] at h12
  nlinarith

theorem amplitude_le (hg : 0 < γ) (hd : 0 < δ) (h1 : δ ≤ 1) :
    2 * amplitude γ δ ≤ δ ^ 2 / 2 := by
  have hc := cost_pos hg
  have he : 2 * amplitude γ δ = δ ^ 2 / 2 * (rate γ * δ ^ 5 / (1024 * cost γ)) := by
    unfold amplitude budget rate
    field_simp
    ring
  rw [he]
  have h5 : δ ^ 5 ≤ 1 := pow_le_one₀ hd.le h1
  apply mul_le_of_le_one_right (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [rate_pos hg, cost_ge γ]

theorem increments_le (hg : 0 < γ) (hd : 0 < δ) (h1 : δ ≤ 1) :
    2 * amplitude γ δ ≤ δ / 2 ∧ 2 * amplitude γ δ / δ ≤ δ / 2 := by
  have ha := amplitude_le hg hd h1
  rw [div_le_iff₀ hd]
  exact ⟨by nlinarith, by nlinarith⟩

theorem next_budget (hg : 0 < γ) (hd : 0 < δ) (h1 : δ ≤ 1) :
    budget γ δ / δ * amplitude γ δ + 1 / δ / δ / 2 * (2 * amplitude γ δ) ^ 2
      ≤ budget γ (δ / 2) := by
  have hc := cost_pos hg
  have h6 : δ ^ 6 ≤ 1 := pow_le_one₀ hd.le h1
  have ht : rate γ * δ ^ 6 + 2 * rate γ ^ 2 ≤ cost γ := by
    unfold cost
    nlinarith [rate_pos hg]
  calc
    _ = (rate γ * δ ^ 6 + 2 * rate γ ^ 2) * (budget γ δ ^ 2 / δ ^ 12) := by
      unfold amplitude rate
      field_simp
    _ ≤ cost γ * (budget γ δ ^ 2 / δ ^ 12) := by gcongr
    _ = _ := by
      unfold budget
      field_simp
      norm_num

@[simp] theorem width_half (ρ δ : ℝ) : width ρ (δ / 2) = width ρ δ - 4 * δ := by
  unfold width
  ring

@[simp] theorem width_start (ρ : ℝ) : width ρ (ρ / 16) = ρ := by unfold width; ring

theorem width_le (hd : δ ≤ ρ / 16) : width ρ δ ≤ ρ := by unfold width; linarith

theorem width_gt (hr : 0 < ρ) (hd : 0 < δ) : 4 * δ < width ρ δ := by unfold width; linarith

end K3HermanRings.Herman
end
