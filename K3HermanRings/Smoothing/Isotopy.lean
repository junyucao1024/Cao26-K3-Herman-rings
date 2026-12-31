module

public import K3HermanRings.Smoothing.Return
import Mathlib.Tactic

/-! # An explicit analytic isotopy from the identity to the return map -/

@[expose] public noncomputable section

namespace K3HermanRings.Smoothing

open Projective Model Penteract Graph Deck Set Filter Metric
open scoped Topology Real



variable {S : Family} {u : Params}

theorem isotopy (h : S.Ready (param u))
    (h₀ : AtCenter S.left (frequency u.2))
    (hc : ∀ r ∈ Icc (0:ℝ) 1, S.Ready (param (along u r))) : Isotopic (f h) := by
  let L (z : ℝ × Phase) :=
    iterateLift S false (along u z.1,z.2 + correction u z.1)
  let R (z : ℝ × Phase) :=
    iterateLift S true (along u z.1,z.2) - correction u z.1
  refine ⟨L,R,fun r hr => ?_⟩
  refine ⟨(translate (correction u r)).trans (f (hc r hr)),?_,?_,fun x => ?_⟩
  · rintro rfl
    have ha : along u 0 = (0,u.2) := by simp [along]
    generalize_proofs h'
    revert h'
    rw [ha,show param (0,u.2) = (0,frequency u.2) from rfl]
    intro h'
    ext x i
    rw [Homeomorph.trans_apply,rotation h' h₀]
    simp [translate,correction]
  · rintro rfl
    have ha : along u 1 = u := by simp [along]
    generalize_proofs h'
    revert h'
    rw [ha]
    intro h'
    ext x i
    simp [translate,correction]
  have ha : AnalyticAt ℝ (fun z : ℝ × Phase => along u z.1) (r,x) :=
    (along_analytic u _).comp analyticAt_fst
  have he : AnalyticAt ℝ (fun z : ℝ × Phase => correction u z.1) (r,x) :=
    (correction_analytic u _).comp analyticAt_fst
  refine ⟨(analytic_iterate (hc r hr) false _).comp_of_eq
    (ha.prod (analyticAt_snd.add he)) rfl,
    ((analytic_iterate (hc r hr) true _).comp_of_eq (ha.prod analyticAt_snd) rfl).sub he,?_,?_⟩
  · unfold L
    rw [iterate_tor (hc r hr),tor_add]
    rfl
  · unfold R
    rw [tor_sub,inverse_tor (hc r hr)]
    rfl

end K3HermanRings.Smoothing
end
