module

public import K3HermanRings.Herman.Comparison
import Mathlib.Tactic

/-! # Selection of the translation and its values on rigid rotations -/

@[expose] public noncomputable section

namespace K3HermanRings.Herman

variable {ρ γ ε : ℝ} {a : Phase} {p q : Field2}

open Classical in
def counter (ρ : ℝ) (a : Phase) (p : Field2) : Phase :=
  if h : ∃ t : CPhase, ∃ u, Solution ρ a p u t then real h.choose else 0

theorem solution_counter (h : ∃ u t, Solution ρ a p u t) :
    ∃ u, Solution ρ a p u (cpx (counter ρ a p)) := by
  have h' : ∃ t, ∃ u, Solution ρ a p u t := by
    obtain ⟨u,t,hS⟩ := h
    exact ⟨t,u,hS⟩
  obtain ⟨u,hS⟩ := h'.choose_spec
  rw [counter, dite_eq_left h', (real_iff _).mp hS.real_t]
  exact ⟨u,hS⟩

theorem Input.solve (H : Input ρ γ a p) : ∃ u, Solution ρ a p u (cpx (counter ρ a p)) :=
  solution_counter H.normal_form

theorem counter_lipschitz (H : Input ρ γ a p) (G : Input ρ γ a q)
    (h : ∀ x : Phase, ‖q (cpx x) - p (cpx x)‖ ≤ ε) :
    ‖counter ρ a q - counter ρ a p‖ ≤ 2 * ε := by
  obtain ⟨u,hu⟩ := H.solve
  obtain ⟨v,hv⟩ := G.solve
  simpa only [← cpx_sub, norm_cpx, norm_sub_rev (counter ρ a p)] using
    compare_counterterms hu hv H.pos h

theorem rigid_solution (hρ : 0 < ρ) (a b : Phase) :
    Solution ρ a (fun _ => cpx b) 0 (cpx b) := by
  refine ⟨regular_const _ 0, fun z _ => by simp, star_cpx _, ?_, ?_, ?_⟩
  · intro z _
    rw [Pi.zero_apply, norm_zero]
    positivity
  · intro z _
    change ‖fderiv ℂ (Function.const CPhase (0 : CPhase)) z‖ ≤ _
    rw [fderiv_const, Pi.zero_apply, norm_zero]
    norm_num
  · intro z _
    simp [error]

/-- Exact calibration in turn coordinates, with no ambiguity modulo the lattice. -/
theorem counter_rotation (hρ : 0 < ρ) (a b : Phase) :
    counter ρ a (fun _ => cpx b) = b := by
  have h := rigid_solution hρ a b
  obtain ⟨u,hu⟩ := solution_counter ⟨_,_,h⟩
  have he := compare_counterterms hu h hρ (ε := 0) (fun _ => by simp)
  rw [← cpx_sub, norm_cpx, mul_zero, norm_le_zero_iff, sub_eq_zero] at he
  exact he

theorem counter_bound (H : Input ρ γ a p) (h : ∀ x : Phase, ‖p (cpx x)‖ ≤ ε) :
    ‖counter ρ a p‖ ≤ 2 * ε := by
  obtain ⟨u,hu⟩ := H.solve
  have h₀ := rigid_solution H.pos a 0
  simpa using compare_counterterms hu h₀ H.pos (ε := ε)
    (fun x => by simpa using h x)

theorem Input.conjugate (H : Input ρ γ a p) (h : counter ρ a p = 0) :
    ∃ u, Solution ρ a p u 0 := by
  obtain ⟨u,hu⟩ := H.solve
  rw [h,cpx_zero] at hu
  exact ⟨u,hu⟩

end K3HermanRings.Herman
end
