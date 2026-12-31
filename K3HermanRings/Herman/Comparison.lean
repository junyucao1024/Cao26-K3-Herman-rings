module

public import K3HermanRings.Herman.Embedding
import Mathlib.Tactic

/-!
# Continuity and uniqueness of the counterterm

Compare the two conjugated maps in the first embedding's coordinates.
The discrepancy of the embeddings is bounded on the cover. Iterating
rules out any constant drift larger than the uniform one-step error.
This proof does not require a continuous choice of embeddings.
-/

public noncomputable section

namespace K3HermanRings.Herman

variable {ρ ε B : ℝ} {a : Phase} {p q u v : Field2} {t s : CPhase}

/-- A bounded displacement cannot hide a constant translation. -/
theorem drift (m : Phase → CPhase) (a : Phase) (hb : ∀ x, ‖m x‖ ≤ B)
    (he : ∀ x, ‖m (x + a) - m x - t‖ ≤ ε) : ‖t‖ ≤ ε := by
  have h : ∀ n : ℕ, ‖m (n • a) - m 0 - n • t‖ ≤ (n : ℝ) * ε := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have ha := he (n • a)
      rw [succ_nsmul, succ_nsmul, Nat.cast_succ, add_mul, one_mul]
      exact le_trans (le_of_eq (congrArg norm
        (show m (n • a + a) - m 0 - (n • t + t) =
          m (n • a) - m 0 - n • t + (m (n • a + a) - m (n • a) - t) by abel)))
        ((norm_add_le _ _).trans (add_le_add ih ha))
  by_contra! hh
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * B / (‖t‖ - ε))
  rw [div_lt_iff₀ (by linarith : 0 < ‖t‖ - ε)] at hn
  have he' := norm_sub_norm_le (n • t) (m (n • a) - m 0)
  rw [norm_sub_rev (n • t), ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast, Nat.cast_smul_eq_nsmul] at he'
  linarith [h n, norm_sub_le (m (n • a)) (m 0), hb (n • a), hb 0]

private theorem discrepancy (S : Solution ρ a p u t) (P : Solution ρ a q v s)
    (hr : 0 < ρ) :
    ∃ y : Phase → CPhase, (∀ x, y x ∈ Strip (ρ/2)) ∧
      (∀ x, liftMap u (y x) = liftMap v (cpx x)) ∧
      ∀ x, ‖y x - cpx x‖ ≤ ρ/2 := by
  have h := fun x => S.onto_real hr (real (liftMap v (cpx x)))
  choose w hw using h
  have hy (x : Phase) : liftMap u (cpx (w x)) = liftMap v (cpx x) :=
    (hw x).trans (P.real_image hr x)
  refine ⟨fun x => cpx (w x), fun x => cpx_mem (half_pos hr) _, hy, ?_⟩
  intro x
  have he : cpx (w x) - cpx x = v (cpx x) - u (cpx (w x)) := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm (v (cpx x))]
    exact hy x
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  linarith [S.small _ (cpx_mem (half_pos hr) (w x)), P.small _ (cpx_mem (half_pos hr) x)]

private theorem difference (S : Solution ρ a p u t) (P : Solution ρ a q v s)
    (hr : 0 < ρ) (y : Phase → CPhase)
    (hy : ∀ x, y x ∈ Strip (ρ/2)) (he : ∀ x, liftMap u (y x) = liftMap v (cpx x))
    (x : Phase) :
    (y (x+a) - cpx (x+a)) - (y x - cpx x) - (t-s) =
      (q (liftMap v (cpx x)) - p (liftMap v (cpx x))) -
        (u (y (x+a)) - u (y x + cpx a)) := by
  have h₀ := S.conjugacy (hy x)
  have h₁ := P.conjugacy (cpx_mem (half_pos hr) x)
  rw [he x] at h₀
  rw [← cpx_add, ← he (x+a)] at h₁
  rw [liftMap, show liftMap u (y x + cpx a) = y x + cpx a + u (y x + cpx a) from rfl] at h₀
  rw [liftMap, show liftMap u (y (x+a)) = y (x+a) + u (y (x+a)) from rfl] at h₁
  have hq : q (liftMap v (cpx x)) =
      y (x+a) + u (y (x+a)) + s - cpx a - liftMap v (cpx x) := by
    rw [← h₁]; abel
  have hp : p (liftMap v (cpx x)) =
      y x + cpx a + u (y x + cpx a) + t - cpx a - liftMap v (cpx x) := by
    rw [← h₀]; abel
  rw [hq, hp, cpx_add]
  abel

/-- A uniform real-slice estimate, independent of the strip loss. -/
theorem compare_counterterms (S : Solution ρ a p u t) (P : Solution ρ a q v s)
    (hr : 0 < ρ) (h : ∀ x : Phase, ‖q (cpx x) - p (cpx x)‖ ≤ ε) : ‖t-s‖ ≤ 2 * ε := by
  obtain ⟨y,hy,he,hb⟩ := discrepancy S P hr
  let m := fun x => y x - cpx x
  have hstep : ∀ x, ‖m (x+a) - m x - (t-s)‖ ≤ (8 * ε + ‖t-s‖) / 7 := by
    intro x
    have heq := difference S P hr y hy he x
    have hx := h (real (liftMap v (cpx x)))
    rw [P.real_image hr] at hx
    have h₁ := (norm_sub_le _ _).trans
      (add_le_add hx (S.lip (strip_rot (hy x) a) (hy (x+a))))
    rw [← heq] at h₁
    have h₂ : y (x+a) - (y x + cpx a) = m (x+a) - m x := by
      dsimp only [m]
      rw [cpx_add]
      abel
    rw [h₂] at h₁
    change ‖m (x+a) - m x - (t-s)‖ ≤ _ at h₁
    linarith [norm_sub_norm_le (m (x+a) - m x) (t-s)]
  linarith [drift m a hb hstep, norm_nonneg (t-s)]

end K3HermanRings.Herman
end
