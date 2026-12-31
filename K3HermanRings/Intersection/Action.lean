module

public import K3HermanRings.Intersection.PushPull
public import K3HermanRings.Rotation.Preserves
import Mathlib.Tactic

/-! # The deck actions in the intersection pairing -/

@[expose] public noncomputable section

namespace K3HermanRings.Intersection.Pencil

open Set Projective Penteract Deck Volume MeasureTheory Calculus Geometry Residue

variable {s : Param} (h : Good s) (P Q : Pencil s) {U : Surface s ≃ₜ Surface s}

theorem mixed_pre (hU : RegularMap U) (hi : RegularMap U.symm)
    (hv : ∀ ⦃D j⦄, Chart D j → ∀ ⦃z⦄, z ∈ D → ‖omega (U ∘ j) z‖ = ‖omega j z‖) (p) :
    mixed h (P.pre hU) (Q.pre hU) p = mixed h P Q (U p) := by
  obtain ⟨D,j,z,hz,hj,rfl⟩ := atlas h p
  change _ = mixed h P Q ((U ∘ j) z)
  rw [mixed_chart _ _ _ hj hz,mixed_chart h P Q (hj.post U hU hi) hz,hv hj hz]
  rfl

theorem mass_pre (hU : RegularMap U) (hi : RegularMap U.symm)
    (hv : ∀ ⦃D j⦄, Chart D j → ∀ ⦃z⦄, z ∈ D → ‖omega (U ∘ j) z‖ = ‖omega j z‖) :
    mass h (P.pre hU) (Q.pre hU) = mass h P Q := by
  rw [mass_eq,mass_eq]
  simp_rw [mixed_pre h P Q hU hi hv]
  exact (invariant h (f := U) (fun _ _ hj => hj.post U.symm hi hU)).integral_comp
    U.measurableEmbedding _

theorem mass_A :
    mass h (P.pre (A_regular h)) (Q.pre (A_regular h)) = mass h P Q :=
  mass_pre h P Q (A_regular h) (A_regular h) fun _ _ hj _ hz => by rw [A_sign h hj hz,norm_neg]

theorem mass_B :
    mass h (P.pre (B_regular h)) (Q.pre (B_regular h)) = mass h P Q :=
  mass_pre h P Q (B_regular h) (B_regular h) fun _ _ hj _ hz => by rw [B_sign h hj hz,norm_neg]

theorem mass_T (n : ℤ) :
    mass h (P.pre (((Rotation.deck h).power n).regular))
      (Q.pre (((Rotation.deck h).power n).regular)) = mass h P Q :=
  mass_pre h P Q ((Rotation.deck h).power n).regular ((Rotation.deck h).power n).inverse
    fun _ _ hj _ hz => congrArg norm (((Rotation.deck h).power n).volume hj hz)

theorem mass_relation (R S E : Pencil s) {F : Surface s → ℝ} (hf : Smooth F)
    (he : ∀ ⦃j z⦄, HolAt j z → ∀ v, lap (F ∘ j) z v =
      P.normSq j z v + Q.normSq j z v - (2 * R.normSq j z v + 2 * S.normSq j z v)) :
    mass h P E + mass h Q E = 2 * mass h R E + 2 * mass h S E := by
  have hh (p) : Form.coeff h (ddc hf) E p = mixed h P E p + mixed h Q E p -
      (2 * mixed h R E p + 2 * mixed h S E p) := by
    obtain ⟨D,j,z,hz,hj,rfl⟩ := atlas h p
    have hi := digit_ne (E (j z))
    apply mul_left_cancel₀ (sq_pos h hj hz).ne'
    rw [mul_sub,mul_add,mul_add,mul_left_comm _ 2 (mixed h R E _),
      mul_left_comm _ 2 (mixed h S E _)]
    simp only [mixed,Form.product h _ E hj hz hi]
    simp only [form,ddc,he (hj.analytic _ hz)]
    ring
  have hu := exact_zero h E hf
  unfold Form.pair at hu
  have hi (X : Pencil s) := mixed_integrable h X E
  have hi₁ : Integrable (fun p => mixed h P E p + mixed h Q E p) (area h) := (hi P).add (hi Q)
  have hi₂ : Integrable (fun p => 2 * mixed h R E p + 2 * mixed h S E p) (area h) :=
    ((hi R).const_mul _).add ((hi S).const_mul _)
  simp_rw [hh] at hu
  rw [integral_sub hi₁ hi₂,integral_add (hi _) (hi _),
    integral_add ((hi _).const_mul _) ((hi _).const_mul _),integral_const_mul,integral_const_mul] at hu
  exact sub_eq_zero.mp hu

theorem action_A (i : Digit) :
    mass h (left s i) P + mass h ((left s i).pre (A_regular h)) P =
      2 * mass h (right s 0) P + 2 * mass h (right s 1) P :=
  mass_relation h _ _ _ _ P (smooth_A h i) fun _ _ hj => (relation_A h i hj).2

theorem action_B (i : Digit) :
    mass h (right s i) P + mass h ((right s i).pre (B_regular h)) P =
      2 * mass h (left s 0) P + 2 * mass h (left s 1) P :=
  mass_relation h _ _ _ _ P (smooth_B h i) fun _ _ hj => relation_B h i hj

end K3HermanRings.Intersection.Pencil
end
