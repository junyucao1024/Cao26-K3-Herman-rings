module

public import K3HermanRings.Triple.Critical
import Mathlib.Tactic

/-! # The two incidence tests give exactly the common smooth locus -/

@[expose] public noncomputable section

namespace K3HermanRings.Triple

open Projective Model Penteract Cover Geometry Set Filter Metric
open scoped Topology Real

variable {s : Param}

open Function

theorem permutation (i j : Slot) (h : i ≠ j) :
    ∃ σ : Equiv.Perm Slot, σ 2 = i ∧ σ 4 = j := by
  let τ := Equiv.swap (2:Slot) i
  have ht : τ 2 = i := Equiv.swap_apply_left _ _
  have hn : i ≠ τ 4 := by
    rw [← ht]; exact τ.injective.ne (by decide)
  refine ⟨τ.trans (Equiv.swap (τ 4) j),?_,Equiv.swap_apply_left _ _⟩
  rw [Equiv.trans_apply,ht,Equiv.swap_apply_of_ne_of_ne hn h]

theorem no_rank_zero (h : SmoothModels s) : ¬ RankZero (baseChange s) := by
  rintro ⟨i,j,hij,u,hu,hc⟩
  obtain ⟨σ,rfl,rfl⟩ := permutation i j hij
  let v := u ∘ σ
  let F := atTuple v (fun i => hu (σ i))
  have hz (a b : Vec) : contract (baseChange (relabel s σ)) (update (update v 2 a) 4 b) = 0 := by
    simpa only [relabel_contract,update_comp_equiv,Equiv.symm_symm,v,Function.comp_assoc,
      Equiv.self_comp_symm,Function.comp_id] using hc a b
  have he (a : Vec) : Cover.pencil (relabel s σ) F.two.x (F.one.x 0) a = 0 := by
    funext k
    have h' := hz a (basis k)
    have hv : update (update v 2 a) 4 (basis k) = ![v 0,v 1,a,v 3,basis k] := by
      funext l; fin_cases l <;> rfl
    rw [hv] at h'
    exact h'
  exact (h σ).1 F (rank_zero _ F he).1 (rank_zero _ F he).2

theorem good_iff (s : Param) : Good s ↔ SmoothModels s := by
  refine ⟨smooth_models,fun h => ⟨no_critical ?_,no_rank_zero h⟩⟩
  exact (h (Equiv.refl _)).2

end K3HermanRings.Triple
end
