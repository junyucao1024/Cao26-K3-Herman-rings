module

public import K3HermanRings.Penteract.Chart
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-!
# Polynomial avoidance by counting incidence parameters

A polynomial family with fewer than 32 parameters satisfies a nontrivial
relation. Applying it after extension to ℂ excludes nonreal singularities
as well as real ones. No choice of a generic complex point is needed.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Penteract

open MvPolynomial Finset

abbrev Detector := MvPolynomial Word ℝ

theorem substitution {I : Type} (F : Word → MvPolynomial I ℝ) (v : I → ℂ) (p : Detector) :
    aeval (fun i => aeval v (F i)) p = aeval v (aeval F p) := by
  have h : aeval (R := ℝ) (fun i => aeval v (F i)) =
      (aeval v).comp (aeval F) :=
    MvPolynomial.algHom_ext fun i => by simp
  rw [h]
  rfl

theorem dependence {I : Type} [Fintype I] (hI : Fintype.card I < Fintype.card Word)
    (F : Word → MvPolynomial I ℝ) :
    ∃ p : Detector, p ≠ 0 ∧ ∀ v : I → ℂ, aeval (fun i => aeval v (F i)) p = 0 := by
  have hn : ¬ AlgebraicIndependent ℝ F := by
    intro ha
    have h := ha.cardinalMk_le_trdeg
    rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype,
      Cardinal.mk_fintype] at h
    exact hI.not_ge (by exact_mod_cast h)
  unfold AlgebraicIndependent Function.Injective at hn
  push Not at hn
  obtain ⟨p,q,he,hne⟩ := hn
  refine ⟨p-q, sub_ne_zero.mpr hne, fun v => ?_⟩
  rw [substitution, map_sub, he, sub_self, map_zero]

theorem move_polynomial {I : Type} (d : Word) (t : Slot → MvPolynomial I ℝ)
    (s : Tensor5 (MvPolynomial I ℝ)) (v : I → ℂ) :
    (fun w => aeval v (move d t s w)) =
      move d (fun i => aeval v (t i)) (fun u => aeval v (s u)) := by
  funext w
  have hr (a b c : Digit) (y : MvPolynomial I ℝ) :
      aeval v (row a y b c) = row a (aeval v y) b c := by
    unfold row
    split_ifs <;> simp
  simp only [move, contract, chart, map_sum, map_mul, map_prod, hr]

/-- The coordinates in J move, and the coefficients indexed by D vanish
in the moving frame. Only the complementary coefficients are free. -/
def Incidence (d : Word) (J : Finset Slot) (D : Finset Word) (s : Tensor5 ℂ) : Prop :=
  ∃ t : Slot → ℂ, (∀ i, i ∉ J → t i = 0) ∧ ∀ w ∈ D, move d t s w = 0

theorem avoid (d : Word) (J : Finset Slot) (D : Finset Word) (hc : J.card < D.card) :
    ∃ p : Detector, p ≠ 0 ∧ ∀ s : Tensor5 ℂ, Incidence d J D s → aeval s p = 0 := by
  let I := (↥J) ⊕ (↥(Dᶜ : Finset Word))
  have hI : Fintype.card I < Fintype.card Word := by
    simp only [I, Fintype.card_sum, Fintype.card_coe, card_compl]
    have := card_le_univ D
    omega
  let t : Slot → MvPolynomial I ℝ := fun i => if h : i ∈ J then X (.inl ⟨i,h⟩) else 0
  let z : Tensor5 (MvPolynomial I ℝ) :=
    fun w => if h : w ∈ Dᶜ then X (.inr ⟨w,h⟩) else 0
  obtain ⟨p,hp,h⟩ := dependence hI (move d (-t) z)
  refine ⟨p,hp,?_⟩
  rintro s ⟨b,hb,hz⟩
  let v : I → ℂ := Sum.elim (fun i => b i.val) (fun w => move d b s w.val)
  have ht : (fun i => aeval v ((-t) i)) = -b := by
    funext i
    by_cases hi : i ∈ J
    · simp [v,t,hi]
    · simp [t,hi,hb i hi]
  have hv : (fun w => aeval v (z w)) = move d b s := by
    funext w
    by_cases hw : w ∈ D
    · simp [z,hw,hz w hw]
    · simp [v,z,hw]
  have he := h v
  rwa [move_polynomial, ht, hv, move_inverse] at he

/-- Finite unions of exceptional sets are detected by a product. -/
theorem combine {I : Type} [Fintype I] (P : I → Tensor5 ℂ → Prop)
    (h : ∀ i, ∃ p : Detector, p ≠ 0 ∧ ∀ s : Tensor5 ℂ, P i s → aeval s p = 0) :
    ∃ p : Detector, p ≠ 0 ∧ ∀ s : Tensor5 ℂ, (∃ i, P i s) → aeval s p = 0 := by
  classical
  choose p hp hn using h
  refine ⟨∏ i, p i, prod_ne_zero_iff.mpr fun i _ => hp i, ?_⟩
  rintro s ⟨i,hi⟩
  rw [map_prod]
  exact prod_eq_zero (mem_univ i) (hn i s hi)

end K3HermanRings.Penteract
end
