module

public import K3HermanRings.Orbit.Coordinates
import Mathlib.Tactic

/-! # Analytic extensions of the automorphism in ambient affine coordinates -/

@[expose] public noncomputable section

namespace K3HermanRings.Orbit

open Projective Intersection K3HermanRings.Lattice Metric Filter Set Penteract
open scoped Topology

variable {s t : Param} {d b : Choice} {p : Surface s} {u : Lift}

def component (i : Ax) (u : Lift) : Vec := ![u.1 0,u.2 0,u.1 1,u.2 1] i

theorem component_hol (i : Ax) (j : Digit) (u : Lift) :
    AnalyticAt ℂ (fun w => component i w j) u := by
  have hd : Differentiable ℂ (fun w => component i w j) := by
    fin_cases i <;> simp [component] <;> fun_prop
  exact hd.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ _ (mem_univ _)

theorem component_rep (h : Represents u p) (i : Ax) :
    component i u ≠ 0 ∧ point (component i u) = H s i p := by
  have h₁ := congrArg Prod.fst h.eq
  have h₂ := congrArg Prod.snd h.eq
  fin_cases i
  · exact ⟨h.first 0,congrFun h₁ 0⟩
  · exact ⟨h.second 0,congrFun h₂ 0⟩
  · exact ⟨h.first 1,congrFun h₁ 1⟩
  · exact ⟨h.second 1,congrFun h₂ 1⟩

def ratios (d : Choice) (u : Lift) : Space :=
  fun i => component i u (d i + 1) / component i u (d i)

theorem ratios_eq (h : Represents u p) (d : Choice) :
    ratios d u = read d p :=
  funext fun i => (affine_eq (component_rep h i).1 (component_rep h i).2 (d i)).symm

theorem fit_iff (h : Represents u p) : Fit d p ↔ ∀ i, component i u (d i) ≠ 0 :=
  forall_congr' fun i => digit_iff (component_rep h i).1 (component_rep h i).2

theorem ratios_hol (h : Represents u p) (hp : Fit d p) : AnalyticAt ℂ (ratios d) u :=
  AnalyticAt.pi fun i => (component_hol i _ _).div (component_hol i _ _) ((fit_iff h).mp hp i)

theorem extension {T : Surface s → Surface t} (h : RegularMap T)
    (hp : Fit d p) (ht : Fit b (T p)) :
    ∃ F : Space → Space, AnalyticAt ℂ F (read d p) ∧
      ∀ᶠ z in 𝓝 (read d p), ∀ q : Surface s, Fit d q → read d q = z →
        Fit b (T q) ∧ F z = read b (T q) := by
  obtain ⟨D,G,hD,hG,hn,he⟩ := h hp.rep
  have hs := he hp.rep hn
  have hl := lift_hol d (read d p)
  have hg := (hG.analytic _).comp hl
  have ha' : AnalyticAt ℂ (ratios b) ((G ∘ lift d) (read d p)) := ratios_hol hs ht
  refine ⟨ratios b ∘ (G ∘ lift d),ha'.comp hg,?_⟩
  have ha : ∀ᶠ z in 𝓝 (read d p), ∀ i, component i (G (lift d z)) (b i) ≠ 0 :=
    eventually_all.mpr fun i => ((component_hol i _ _).comp hg).continuousAt.eventually_ne
      ((fit_iff hs).mp ht i)
  filter_upwards [ha,(hD.diff.continuous.continuousAt.comp hl.continuousAt).eventually_ne hn]
    with z hz hz' q hq heq
  subst z
  exact ⟨(fit_iff (he hq.rep hz')).mpr hz,ratios_eq (he hq.rep hz') b⟩

theorem lipschitz {T : Surface s → Surface t} (h : RegularMap T)
    (hp : Fit d p) (ht : Fit b (T p)) :
    ∃ K : ℝ, ∃ r > 0, ∀ q y : Surface s, Close d p q r → Close d p y r →
      Close b (T q) (T y) (K * ‖read d y - read d q‖) := by
  obtain ⟨F,hF,he⟩ := extension h hp ht
  obtain ⟨K,U,hu,hl⟩ := hF.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hu he)
  refine ⟨K,r,hr,?_⟩
  intro q y hq hy
  have h₁ := hs (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hq.2))
  have h₂ := hs (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hy.2))
  have hf := h₁.2 q hq.1 rfl
  have hg := h₂.2 y hy.1 rfl
  have hh := hl.dist_le_mul _ h₂.1 _ h₁.1
  rw [hf.2,hg.2,dist_eq_norm,dist_eq_norm] at hh
  exact ⟨hg.1,hh⟩

end K3HermanRings.Orbit
end
