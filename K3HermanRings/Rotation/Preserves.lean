module

public import K3HermanRings.Rotation.Closure
import Mathlib.Tactic

/-! # The rotation seen by each limit of iterates -/

@[expose] public noncomputable section

namespace K3HermanRings.Rotation

open Set Projective Residue Penteract Filter
open scoped Topology

variable {s : Param} {T : Surface s ≃ₜ Surface s} {a b : TwoTorus} {r : ℝ}
  {U : Set CPhase} {u : CPhase} {j : CPhase → Surface s} {f : Surface s → Surface s}

structure Preserves (T : Surface s ≃ₜ Surface s) : Prop where
  regular : RegularMap T
  inverse : RegularMap T.symm
  volume : ∀ ⦃U j⦄, Chart U j → ∀ ⦃u⦄, u ∈ U → omega (T ∘ j) u = omega j u

theorem deck (h : Good s) : Preserves (Deck.T h) :=
  ⟨Deck.T_regular h,Deck.T_inv_regular h,fun _ _ hj _ hu => T_preserves h hj hu⟩

theorem Preserves.push (h : Preserves T) (hj : Chart U j) : Chart U (T ∘ j) :=
  hj.post T h.regular h.inverse

theorem Preserves.back (h : Preserves T) : Preserves T.symm := by
  refine ⟨h.inverse,h.regular,?_⟩
  intro U j hj u hu
  have he := h.volume (hj.post T.symm h.inverse h.regular) hu
  have hh : T ∘ (T.symm ∘ j) = j := funext fun _ => T.apply_symm_apply _
  rwa [hh,eq_comm] at he

theorem Preserves.mul {S : Surface s ≃ₜ Surface s} (h : Preserves T) (g : Preserves S) :
    Preserves (T * S) :=
  ⟨h.regular.comp g.regular,g.inverse.comp h.inverse,fun _ _ hj _ hu =>
    (h.volume (g.push hj) hu).trans (g.volume hj hu)⟩

theorem Preserves.power (h : Preserves T) (n : ℤ) : Preserves (T^n) := by
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    exact ⟨regular_id _,regular_id _,fun _ _ _ _ _ => rfl⟩
  | succ i ih =>
    rw [zpow_add,zpow_one]
    exact ih.mul h
  | pred i ih =>
    rw [sub_eq_add_neg,zpow_add,zpow_neg T 1,zpow_one]
    exact ih.mul h.back

theorem Limit.spins (hf : Limit T a b f) (hj : Linearizes T r a j)
    (hu : u ∈ annuli r) : f (j u) = j (spin b u) := by
  obtain ⟨l,hl,ha,ht⟩ := hf.filter
  have hv : Tendsto (fun n : ℤ => spin (n • a) u) l (𝓝 (spin b u)) :=
    (spin_cont.tendsto _).comp (ha.prodMk_nhds tendsto_const_nhds)
  exact tendsto_nhds_unique (tendsto_pi_nhds.mp ht (j u))
    (((hj.chart.analytic _ ((spin_mem b).mpr hu)).cont.tendsto.comp hv).congr'
      (Eventually.of_forall fun n => (hj.iterate hu n).symm))

theorem Limit.neg (hf : Limit T a b f) : Limit T (-a) (-b) f := by
  obtain ⟨l,hl,ha,ht⟩ := hf.filter
  have hn : Tendsto (fun n : ℤ => n • (-a)) l (𝓝 (-b)) := by simpa using ha.neg
  exact mem_closure_of_tendsto (hn.prodMk_nhds ht) (Eventually.of_forall fun n =>
    mem_range_self (f := powers T (-a)) n)

end K3HermanRings.Rotation
end
