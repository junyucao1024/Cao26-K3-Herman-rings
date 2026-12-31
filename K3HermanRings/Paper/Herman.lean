module

public import K3HermanRings.Numerals
public import K3HermanRings.Herman.Selection
import Mathlib.Tactic

/-! # Herman's theorem in two variables with a Lipschitz correction -/

@[expose] public noncomputable section

open scoped K3HermanRings.Numerals

namespace K3HermanRings.Paper

open Set Filter
open scoped Topology Real ENNReal



abbrev Field := CPhase → CPhase

def strip (r : ℝ) := {z : CPhase | ∀ i, |(z i).im| < r}

def PeriodicAnalytic (r : ℝ) (u : Field) :=
  DifferentiableOn ℂ u (strip r) ∧
  (∀ i : Fin 2, ∀ z ∈ strip r, u (z + Pi.single i 1) = u z) ∧
  (∀ z ∈ strip r, u (star z) = star (u z))

def Small (ρ ε : ℝ) (p : Field) :=
  PeriodicAnalytic (2*ρ) p ∧ ∀ z ∈ strip (2*ρ), ‖p z‖ ≤ ε

def Corrected (ρ : ℝ) (a : Phase) (p u : Field) (t : Phase) :=
  PeriodicAnalytic (ρ/2) u ∧ ∀ z ∈ strip (ρ/2),
    ‖u z‖ ≤ ρ/4 ∧ ‖fderiv ℂ u z‖ ≤ 1/8 ∧
    z + u z + p (z + u z) + cpx a = z + cpx a + u (z + cpx a) + cpx t

def NormalForm (ρ : ℝ) (a : Phase) :=
  ∃ ε > (0:ℝ), ∃ θ : Field → Phase,
    (∀ p, Small ρ ε p → ∃ u, Corrected ρ a p u (θ p)) ∧
    (∀ b, θ (fun _ => cpx b) = b) ∧
    ∀ p q δ, Small ρ ε p → Small ρ ε q → (∀ x, ‖q (cpx x) - p (cpx x)‖ ≤ δ) →
      ‖θ q - θ p‖ ≤ 2 * δ

def Adjustment (r : ℝ) (a : Phase) :=
  ∀ (p : ℝ × Phase → Field) (P : ℝ × Phase → Prop),
    (∀ᶠ y in 𝓝 ((0:ℝ),a), PeriodicAnalytic r (p y) ∧
      ∀ z ∈ strip r, ContinuousAt (fun w : (ℝ × Phase) × CPhase => p w.1 w.2) (y,z)) →
    (∀ᶠ b in 𝓝 a, ∀ z ∈ strip r, p (0,b) z = cpx (b-a)) →
    (∀ᶠ y in 𝓝 ((0:ℝ),a), P y) →
    ∃ ρ > (0:ℝ), 2*ρ < r ∧ ∀ᶠ l : ℝ in 𝓝 0, ∃ b, P (l,b) ∧
      ∃ u, Corrected ρ a (p (l,b)) u 0

section Proofs

open Herman

variable {r ρ γ : ℝ} {a : Phase}

theorem corrected {p u : Field} {t : Phase} (h : Solution ρ a p u (cpx t)) :
    Corrected ρ a p u t :=
  ⟨⟨h.regular.hol,h.regular.per,h.real⟩,fun z hz => ⟨h.small z hz,h.deriv z hz,h.conjugacy hz⟩⟩

theorem normal_form (hρ : 0 < ρ) (hu : ρ ≤ 1) (hg : 0 < γ)
    (hd : AngleDC (2*π*γ) (radians a)) : NormalForm ρ a := by
  have hi (p) (hp : Small ρ (budget γ (ρ/16)) p) : Input ρ γ a p :=
    ⟨hρ,hu,hg,(radians_DC _ _).mp hd,⟨hp.1.1,hp.1.2.1⟩,hp.1.2.2,hp.2⟩
  refine ⟨_,budget_pos hg (show 0 < ρ / 16 by positivity),counter ρ a,?_,counter_rotation hρ a,
    fun p q _ hp hq => counter_lipschitz (hi p hp) (hi q hq)⟩
  intro p hp
  obtain ⟨u,hu⟩ := (hi p hp).solve
  exact ⟨u,corrected hu⟩

theorem adjust (hr : 0 < r) (hg : 0 < γ)
    (hd : AngleDC (2*π*γ) (radians a)) : Adjustment r a := by
  intro p P hp hb hP
  have hs : ∀ᶠ y in 𝓝 ((0:ℝ),a), Slice r p y :=
    hp.mono fun _ h => ⟨⟨h.1.1,h.1.2.1⟩,h.1.2.2,h.2⟩
  obtain ⟨ρ,hρ,hr',h⟩ := Herman.select hr ((radians_DC _ _).mp hd) hg hs hb hP
  refine ⟨ρ,hρ,hr',?_⟩
  filter_upwards [h] with l hl
  obtain ⟨b,hb',u,hu⟩ := hl
  exact ⟨b,hb',u,corrected (by rwa [cpx_zero])⟩

end Proofs
end K3HermanRings.Paper
end
