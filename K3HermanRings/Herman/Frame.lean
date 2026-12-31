module

public import K3HermanRings.Herman.Cohomology
import Mathlib.Tactic

/-!
# The moving frame and the mean equation

For a near-identity embedding the frame is its derivative at the translated
argument. We invert it before averaging. This order is important for the
nonconstant part of the linearized equation.
-/

public noncomputable section

namespace K3HermanRings.Herman

open KAM Set MeasureTheory

variable {r A b : ℝ} {f : Field2} {M : CPhase → End2}

theorem inverse_near_id {L : End2} (hb : b ≤ 1/2) (h : ‖L - 1‖ ≤ b) :
    IsUnit L ∧ ‖Ring.inverse L‖ ≤ 2 ∧ ‖Ring.inverse L - 1‖ ≤ 2 * b := by
  have hu : IsUnit L := by
    have hh : ‖1 - L‖ < 1 := by rw [norm_sub_rev]; linarith
    simpa using isUnit_one_sub_of_norm_lt_one hh
  have hdiff : ‖Ring.inverse L - 1‖ ≤ b * ‖Ring.inverse L‖ := by
    have he : Ring.inverse L - 1 = (1 - L) * Ring.inverse L := by
      rw [sub_mul, one_mul, Ring.mul_inverse_cancel _ hu]
    rw [he]
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rwa [norm_sub_rev]
  have htwo : ‖Ring.inverse L‖ ≤ 2 := by
    have ht := norm_sub_norm_le (Ring.inverse L) 1
    rw [norm_one] at ht
    linarith [mul_le_mul_of_nonneg_right hb (norm_nonneg (Ring.inverse L))]
  exact ⟨hu, htwo, hdiff.trans (by nlinarith [(norm_nonneg _).trans h])⟩

theorem inverse_apply {L : End2} (hL : IsUnit L) (w : CPhase) :
    L (Ring.inverse L w) = w := by
  change (L * Ring.inverse L) w = w
  rw [Ring.mul_inverse_cancel _ hL]
  rfl

theorem regular_apply (hM : Regular r M) (hf : Regular r f) :
    Regular r (fun z => M z (f z)) := by
  refine ⟨hM.hol.clm_apply hf.hol, ?_⟩
  intro i z hz
  rw [hM.per i z hz, hf.per i z hz]

theorem bound_apply (hM : Bound r M b) (hf : Bound r f A) :
    Bound r (fun z => M z (f z)) (b * A) := by
  intro z hz
  exact ((M z).le_opNorm _).trans
    (mul_le_mul (hM z hz) (hf z hz) (norm_nonneg _) ((norm_nonneg _).trans (hM z hz)))

theorem regular_inverse (hM : Regular r M) (hu : ∀ z ∈ Strip r, IsUnit (M z)) :
    Regular r (fun z => Ring.inverse (M z)) :=
  ⟨fun z hz => ((hM.atPoint hz).inverse (hu z hz)).differentiableWithinAt,
    fun i z hz => by rw [hM.per i z hz]⟩

section Integration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E] {u v : CPhase → E}

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
theorem real_continuous (hr : 0 < r) (hu : Regular r u) : Continuous (u ∘ cpx) :=
  hu.hol.continuousOn.comp_continuous continuous_cpx (cpx_mem hr)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem average_const (w : E) : average (fun _ => w) = w := by
  unfold average torusAverage
  rw [setIntegral_const, measureReal_def, volume_unitCube]
  simp

omit [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
theorem average_sub (hr : 0 < r) (hu : Regular r u) (hv : Regular r v) :
    average (u - v) = average u - average v :=
  integral_sub (integrableOn_unitCube_of_continuous (real_continuous hr hu))
    (integrableOn_unitCube_of_continuous (real_continuous hr hv))

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
theorem average_le (hr : 0 < r) (h : Bound r u A) : ‖average u‖ ≤ A :=
  norm_torusAverage_le_of_strip_bound hr h

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
theorem regular_const (r : ℝ) (w : E) : Regular r (fun _ => w) :=
  ⟨differentiableOn_const _, fun _ _ _ => rfl⟩

end Integration

theorem average_apply (hr : 0 < r) (hM : Regular r M) (x : CPhase) :
    average (fun z => M z x) = average M x :=
  (ContinuousLinearMap.integral_apply
    (integrableOn_unitCube_of_continuous (real_continuous hr hM)) x).symm

/-- Solve the mean equation before the small-divisor inversion. -/
theorem mean_equation (hr : 0 < r) (hM : Regular r M) (hn : ∀ z ∈ Strip r, ‖M z - 1‖ ≤ 1/8)
    (hf : Regular r f) (hb : Bound r f A) :
    ∃ t : CPhase, ‖t‖ ≤ 4 * A ∧ ∃ u : Field2, Regular r u ∧ Bound r u (10 * A) ∧
      average u = 0 ∧ ∀ z ∈ Strip r, M z (u z) = f z - t := by
  let N := fun z => Ring.inverse (M z)
  have hi := fun z hz => inverse_near_id (by norm_num) (hn z hz)
  have hN : Regular r N := regular_inverse hM fun z hz => (hi z hz).1
  have hbN : Bound r N 2 := fun z hz => (hi z hz).2.1
  have hav : ‖average N - 1‖ ≤ 1/2 := by
    rw [← average_const (1 : End2), ← average_sub hr hN (regular_const _ _)]
    exact average_le hr (fun z hz => (hi z hz).2.2.trans (by norm_num))
  have hiN := inverse_near_id le_rfl hav
  let F := fun z => N z (f z)
  let t := Ring.inverse (average N) (average F)
  have ht : ‖t‖ ≤ 4 * A := by
    refine ((Ring.inverse (average N)).le_opNorm _).trans ?_
    exact (mul_le_mul hiN.2.1 (average_le hr (bound_apply hbN hb))
      (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  let G := fun z => N z t
  have hrF : Regular r F := regular_apply hN hf
  have hrG : Regular r G := regular_apply hN (regular_const _ _)
  refine ⟨t, ht, F-G, hrF.sub hrG, ?_, ?_, ?_⟩
  · intro z hz
    refine (norm_sub_le _ _).trans ?_
    have hG : Bound r G (2 * (4 * A)) := bound_apply hbN (fun _ _ => ht)
    exact (add_le_add (bound_apply hbN hb z hz) (hG z hz)).trans_eq (by ring)
  · rw [average_sub hr hrF hrG, show average G = average N t from average_apply hr hN t]
    exact sub_eq_zero.mpr (inverse_apply hiN.1 (average F)).symm
  · intro z hz
    dsimp only [Pi.sub_apply, F, G, N]
    rw [map_sub, inverse_apply (hi z hz).1, inverse_apply (hi z hz).1]

end K3HermanRings.Herman
end
