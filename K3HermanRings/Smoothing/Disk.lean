module

public import K3HermanRings.Numerals
public import K3HermanRings.Dynamics.Realization
import Mathlib.Tactic

/-! # A single direction works on an entire open disk of prescribed rotations -/

@[expose] public noncomputable section

open scoped K3HermanRings.Numerals

namespace K3HermanRings.Smoothing

open Projective Model Penteract Graph Deck Set Filter Metric
open scoped Topology Real



def turns (α : Phase) : Phase := fun i => α i / (2*π)

@[simp] theorem radians_turns (α : Phase) : radians (turns α) = α := by
  funext i
  rw [radians,turns,mul_div_cancel₀ _ (by positivity)]

@[simp] theorem turns_radians (a : Phase) : turns (radians a) = a := by
  funext i
  rw [turns,radians,mul_div_cancel_left₀ _ (by positivity)]

theorem turn_DC {γ : ℝ} {α : Phase} (h : AngleDC γ α) :
    DC (γ / (2*π)) (turns α) := by
  rwa [← radians_DC,radians_turns,mul_div_cancel₀ _ (by positivity)]

def disk (α₀ : Phase) (r : ℝ) :=
  {α : Phase | (α 0 - α₀ 0)^2 + (α 1 - α₀ 1)^2 < r^2}

theorem disk_sub (α₀ : Phase) {r : ℝ} (hr : 0 < r) : disk α₀ r ⊆ ball α₀ r := by
  intro α hα
  change (α 0 - α₀ 0)^2 + (α 1 - α₀ 1)^2 < r^2 at hα
  rw [mem_ball,dist_pi_lt_iff hr]
  intro i
  rw [Real.dist_eq,abs_lt]
  fin_cases i <;> dsimp <;> constructor <;>
    nlinarith [sq_nonneg (α 0 - α₀ 0),sq_nonneg (α 1 - α₀ 1)]

theorem disk_window {α : Phase} (hw : turns α ∈ window) (i : Digit) : |α i| < π := by
  have hi := (hw i).1
  rw [turns,abs_div,abs_of_pos (by positivity : 0 < 2*π),div_lt_iff₀ (by positivity)] at hi
  linarith

/-- The KAM radius is fixed before the choice of the smoothing scale.
An arbitrary neighborhood of the singular parameter may be prescribed. -/
def Prescribes (v : Param) (α : Phase) (γ : ℝ) :=
  ∀ V ∈ 𝓝 (turns α), ∃ r > (0:ℝ), ∀ᶠ l : ℝ in 𝓝[≠] 0,
    ∃ b ∈ V, ∃ R : Realization, R.s = smooth v (l,b) ∧ R.r = r ∧ radians R.a = α ∧ 2*π*R.γ = γ

theorem prescribed_rotation :
    ∃ v : Param, v ≠ 0 ∧ ∃ α₀ : Phase, ∃ r > (0:ℝ), ∀ α ∈ disk α₀ r,
      (∀ i, |α i| < π) ∧ ∀ γ > (0:ℝ), AngleDC γ α → Prescribes v α γ := by
  obtain ⟨v,hv,x,δ,hδ,hw,hg⟩ := good_pencil
  have hu : Continuous turns := by unfold turns; fun_prop
  obtain ⟨r,hr,hs⟩ := isOpen_iff.mp (isOpen_ball.preimage hu) (radians x)
    (by simpa using hδ : radians x ∈ turns ⁻¹' ball x δ)
  refine ⟨v,hv,radians x,r,hr,fun α hα => ?_⟩
  have ha : turns α ∈ ball x δ := hs (disk_sub _ hr hα)
  refine ⟨disk_window (hw (ball_subset_closedBall ha)),?_⟩
  intro γ hγ hd V hV
  have hp : 0 < γ / (2*π) := by positivity
  obtain ⟨S,hv',he,ρ,hρ,hρ',hs'⟩ := prescribed hw hg ha hp (turn_DC hd) hV
  subst v
  refine ⟨2*π*(ρ/2),by positivity,?_⟩
  filter_upwards [hs',eventually_mem_nhdsWithin] with l hl hl'
  obtain ⟨b,hb,hR,hg',u,hu'⟩ := hl
  let D : Selected := ⟨S,(l,b),ρ,u,γ/(2*π),hR,hl',hg',hp,he.symm ▸ turn_DC hd,hρ,hρ',hu'⟩
  exact ⟨b,hb,exampleOf D,rfl,rfl,(congrArg radians he).trans (radians_turns _),
    mul_div_cancel₀ _ (by positivity)⟩

end K3HermanRings.Smoothing
end
