module

public import K3HermanRings.Herman.NormalForm
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Tactic

/-!
# Injectivity and openness of the analytic conjugating lift

A uniform derivative bound yields global injectivity on the convex strip.
On its real slice the inverse equation is a contraction on the complete
covering space. Local complex inverses follow from the same derivative bound.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Herman

open Set Filter
open scoped Topology NNReal

variable {ρ : ℝ} {a : Phase} {p u : Field2} {t z w : CPhase}

theorem Solution.lip (S : Solution ρ a p u t) (hz : z ∈ Strip (ρ/2))
    (hw : w ∈ Strip (ρ/2)) :
    ‖u w - u z‖ ≤ 1/8 * ‖w - z‖ :=
  (KAM.convex_complexStrip _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun _ h => S.regular.atPoint h) S.deriv hz hw

theorem Solution.inj (S : Solution ρ a p u t) : InjOn (liftMap u) (Strip (ρ/2)) := by
  intro z hz w hw he
  have he' : u w - u z = z - w := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm]
    exact he.symm
  have hb := S.lip hz hw
  rw [he', norm_sub_rev] at hb
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith [norm_sub_rev z w]))

theorem Solution.real_image (S : Solution ρ a p u t) (hρ : 0 < ρ) (x : Phase) :
    cpx (K3HermanRings.real (liftMap u (cpx x))) = liftMap u (cpx x) := by
  apply (real_iff _).mp
  rw [liftMap, star_add, star_cpx, S.real.real (half_pos hρ)]

theorem Solution.onto_real (S : Solution ρ a p u t) (hρ : 0 < ρ) (y : Phase) :
    ∃ x : Phase, liftMap u (cpx x) = cpx y := by
  let f (x : Phase) := y - K3HermanRings.real (u (cpx x))
  have hf : ContractingWith (1/8 : ℝ≥0) f := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x x' => ?_⟩
    have h := S.lip (cpx_mem (half_pos hρ) x') (cpx_mem (half_pos hρ) x)
    rw [← cpx_sub, norm_cpx] at h
    have hreal (x : Phase) : cpx (K3HermanRings.real (u (cpx x))) = u (cpx x) :=
      (real_iff _).mp (S.real.real (half_pos hρ) x)
    dsimp only [f]
    rw [dist_sub_left, dist_eq_norm, ← norm_cpx, cpx_sub, hreal, hreal, dist_eq_norm]
    simpa using h
  let x := hf.fixedPoint f
  have he : y - K3HermanRings.real (u (cpx x)) = x := hf.fixedPoint_isFixedPt
  refine ⟨x, ?_⟩
  have hc := congrArg cpx (sub_eq_iff_eq_add.mp he)
  rw [cpx_add, (real_iff _).mp (S.real.real (half_pos hρ) x)] at hc
  exact hc.symm

theorem Solution.analytic (S : Solution ρ a p u t) :
    AnalyticOnNhd ℂ (liftMap u) (Strip (ρ/2)) :=
  (differentiableOn_id.add S.regular.hol).analyticOnNhd_of_finiteDimensional (strip_open _)

theorem Solution.local_equiv (S : Solution ρ a p u t) (hz : z ∈ Strip (ρ/2)) :
    ∃ L : CPhase ≃L[ℂ] CPhase, HasStrictFDerivAt (liftMap u) (L : End2) z := by
  have h₁ : ‖frame u z - 1‖ ≤ 1/8 := by simpa [frame] using S.deriv z hz
  have h₂ := (inverse_near_id (by norm_num) h₁).1
  have h₃ := (S.analytic z hz).hasStrictFDerivAt
  rw [(liftMap_deriv S.regular hz).fderiv] at h₃
  exact ⟨ContinuousLinearEquiv.ofUnit h₂.unit, h₃⟩

theorem Solution.open_at (S : Solution ρ a p u t) (hz : z ∈ Strip (ρ/2)) :
    map (liftMap u) (𝓝 z) = 𝓝 (liftMap u z) := by
  obtain ⟨L,hL⟩ := S.local_equiv hz
  exact hL.map_nhds_eq_of_equiv

theorem Solution.periodic (S : Solution ρ a p u t) (hz : z ∈ Strip (ρ/2)) (k : Mode) :
    liftMap u (z + fun i => (k i : ℂ)) = liftMap u z + fun i => (k i : ℂ) := by
  rw [liftMap, KAM.periodic_int_shift S.regular.per k hz, liftMap, add_right_comm]

end K3HermanRings.Herman
end
