module

public import K3HermanRings.Picard.Potentials
import Mathlib.Tactic

/-! # Testing a putative exact relation against a pencil -/

@[expose] public noncomputable section

namespace K3HermanRings.Picard

open Projective Geometry Cover Model Penteract Deck Intersection Pencil Set Filter Calculus MeasureTheory
  K3HermanRings.Lattice Residue Volume
open scoped Topology Real ContDiff

variable {s : Param} {p : Surface s}

variable {ι : Type} [Fintype ι] (h : Good s)

/-- A global potential for a sum of Chern forms forces its intersection
number with every holomorphic pencil to vanish. -/
theorem test (P : ι → Pencil s) (a : ι → ℝ) (Q : Pencil s)
    (he : ∑ i, a i • c₁ (P i) = 0) : ∑ i, a i * mass h (P i) Q = 0 := by
  have hx : (∑ i, a i • fsForm (P i)) ∈ exactForms s := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change cl s _ = 0
    rw [map_sum]
    simp only [map_smul]
    exact he
  obtain ⟨F,hF,hf⟩ := hx
  have hi : (fun p => ∑ i, a i * mixed h (P i) Q p) = Form.coeff h (ddc hF) Q := by
    funext p
    obtain ⟨U,j,x,hx,hj,rfl⟩ := atlas h p
    apply mul_left_cancel₀ (sq_pos h hj hx).ne'
    let k := digit (Q (j x))
    have hn : (Q (j x)).rep k ≠ 0 := digit_ne _
    rw [Form.product h _ Q hj hx hn,Finset.mul_sum]
    have ht := hf ⟨U,j,x,ham (Q.localFun j k) x,hj,hx⟩
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,fsForm] at ht
    simp only [ddc,← ht,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm,Pencil.mixed,Form.product h _ Q hj hx hn]
    exact mul_left_comm _ _ _
  have hz := exact_zero h Q hF
  rw [Form.pair,← hi,integral_finsetSum] at hz
  · simpa only [integral_const_mul,mass_eq] using hz
  · exact fun i _ => (mixed_integrable h (P i) Q).const_mul _

def generator (s : Param) (i : Ax) : Class s := c₁ (H s i)

include h in
theorem independent : LinearIndependent ℝ (generator s) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  apply gram_kernel
  intro j
  have ht := test h (H s) a (H s j) ha
  have he (i : Ax) : gram i j = mass h (H s i) (H s j) / π^2 := (intersection h _ _).symm
  simp_rw [he,← mul_div_assoc,← Finset.sum_div,ht,zero_div]

end K3HermanRings.Picard
end
