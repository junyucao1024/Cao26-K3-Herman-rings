module

public import K3HermanRings.Herman.Iteration
import Mathlib.Tactic

/-!
# Herman normal form for the analytic family

The target frequency is fixed throughout the iteration. The translation
in this theorem is in the range of the map, as in the manuscript.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Herman

open Filter Set
open scoped Topology

structure Solution (ρ : ℝ) (a : Phase) (p u : Field2) (t : CPhase) : Prop where
  regular : Regular (ρ/2) u
  real : RealOnStrip (ρ/2) u
  real_t : star t = t
  small : Bound (ρ/2) u (ρ/4)
  deriv : Bound (ρ/2) (fderiv ℂ u) (1/8)
  eqn : ∀ z ∈ Strip (ρ/2), error a p u t z = 0

variable {ρ γ : ℝ} {a : Phase} {p U : Field2} {T : CPhase}
  {u : ℕ → Field2} {t : ℕ → CPhase}

theorem Solution.conjugacy (S : Solution ρ a p U T) {z : CPhase} (hz : z ∈ Strip (ρ/2)) :
    liftMap p (liftMap U z) + cpx a = liftMap U (z + cpx a) + T := by
  have he := S.eqn z hz
  unfold error at he
  have hp : p (liftMap U z) = T + U (z + cpx a) - U z := by
    rw [sub_eq_zero, sub_eq_iff_eq_add, add_comm, ← eq_sub_iff_add_eq] at he
    exact he
  rw [liftMap, hp]
  unfold liftMap
  abel

theorem Iteration.error_zero (I : Iteration ρ γ a p u t) (H : Input ρ γ a p)
    {z : CPhase} (hz : z ∈ Strip (ρ/2)) :
    Tendsto (fun n => error a p (u n) (t n) z) atTop (𝓝 0) := by
  apply squeeze_zero_norm _ (summable_scale ρ).tendsto_atTop_zero
  intro n
  have U := I.approx n
  have hd := U.pos
  refine (U.err z (strip_mono (by unfold width; linarith : ρ/2 ≤ width ρ (scale ρ n)) hz)).trans ?_
  have h1 : scale ρ n ≤ 1 := by linarith [U.size,H.unit]
  linarith [budget_le H.gamma hd h1, budget_pos H.gamma hd]

theorem Iteration.solve (I : Iteration ρ γ a p u t) (H : Input ρ γ a p)
    (hT : Tendsto t atTop (𝓝 T)) (hd : DifferentiableOn ℂ U (Strip (ρ/2)))
    (hu : ∀ z ∈ Strip (ρ/2), Tendsto (fun n => u n z) atTop (𝓝 (U z)))
    (hD : ∀ z ∈ Strip (ρ/2),
      Tendsto (fun n => fderiv ℂ (u n) z) atTop (𝓝 (fderiv ℂ U z))) :
    Solution ρ a p U T := by
  have hs (n : ℕ) : Strip (ρ/2) ⊆ Strip (width ρ (scale ρ n)) :=
    strip_mono (by unfold width; linarith [(I.approx n).pos])
  have hb : Bound (ρ/2) U (ρ/4) := by
    intro z hz
    exact le_of_tendsto (hu z hz).norm (Eventually.of_forall fun n =>
      ((I.approx n).small z (hs n hz)).trans (by linarith [(I.approx n).pos]))
  refine ⟨⟨hd, ?_⟩, ?_, ?_, hb, ?_, ?_⟩
  · intro i z hz
    apply tendsto_nhds_unique (hu _ (strip_period hz i))
    exact (hu z hz).congr' (Eventually.of_forall fun n =>
      ((I.approx n).regular.per i z (hs n hz)).symm)
  · intro z hz
    apply tendsto_nhds_unique (hu _ (strip_star hz))
    exact (hu z hz).star.congr' (Eventually.of_forall fun n => ((I.approx n).real z (hs n hz)).symm)
  · exact tendsto_nhds_unique hT.star (hT.congr'
      (Eventually.of_forall fun n => (I.approx n).real_t.symm))
  · intro z hz
    exact le_of_tendsto (hD z hz).norm (Eventually.of_forall fun n =>
      (I.approx n).derivative z (hs n hz))
  · intro z hz
    have hmem : liftMap U z ∈ Strip (2 * ρ) := strip_add hz (hb z hz) (by linarith [H.pos])
    have hL : Tendsto (fun n => liftMap (u n) z) atTop (𝓝 (liftMap U z)) :=
      tendsto_const_nhds.add (hu z hz)
    have hp := (H.regular.atPoint hmem).continuousAt.tendsto.comp hL
    exact tendsto_nhds_unique ((((hu z hz).add hp).sub (hu _ (strip_rot hz a))).sub hT)
      (I.error_zero H hz)

theorem Input.normal_form (H : Input ρ γ a p) : ∃ U T, Solution ρ a p U T := by
  obtain ⟨u,t,I⟩ := H.iterate
  obtain ⟨U,T,ht,hd,hu,hD⟩ := I.limit
  exact ⟨U,T,I.solve H ht hd hu hD⟩

end K3HermanRings.Herman
end
