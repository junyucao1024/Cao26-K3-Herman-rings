module

public import K3HermanRings.Double.Characters
public import K3HermanRings.Double.Continuous
import Mathlib.Tactic

/-! # Separating even and odd coefficients by the deck action -/

@[expose] public noncomputable section

namespace K3HermanRings.Double

open Projective Geometry Cover Model Penteract Deck Intersection Set Filter Cech MvPolynomial
open scoped Topology

variable {s : Param} {p : Surface s} {e b : Indices}

abbrev Coeff := Key →₀ ℂ

def term (s : Param) (k : Key) (p : Surface s) := mon k.1 (Y 0 p) * W 0 p ^ k.2.val

def expansion (s : Param) : Coeff →ₗ[ℂ] (Surface s → ℂ) :=
  Finsupp.linearCombination ℂ (term s)

def part (c : Coeff) (L : Finset Weight) (j : Digit) (p : Surface s) :=
  ∑ a ∈ L, c (a,j) * mon a (Y 0 p)

theorem part_cont (hp : p ∈ core s) (c : Coeff) (L : Finset Weight) (j : Digit) :
    ContinuousAt (part c L j) p :=
  tendsto_finsetSum _ (fun a _ => tendsto_const_nhds.mul (mon_cont hp a).tendsto)

theorem pieces (c : Coeff) (p : Surface s) (L : Finset Weight)
    (hc : ∀ k ∈ c.support, k.1 ∈ L) :
    expansion s c p = part c L 0 p + part c L 1 p * W 0 p := by
  classical
  have ht : c.support ⊆ L ×ˢ Finset.univ :=
    fun k hk => Finset.mem_product.mpr ⟨hc k hk,Finset.mem_univ _⟩
  rw [expansion,Finsupp.linearCombination_apply,Finsupp.sum_of_support_subset c ht _
    (by intros; exact zero_smul _ _),Finset.sum_product]
  simp only [part,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,term,Fin.sum_univ_two,
    Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]

theorem expansion_zero (h : Good s) (c : Coeff)
    (he : ∀ p ∈ core s, expansion s c p = 0) : c = 0 := by
  classical
  let L := c.support.image Prod.fst
  have hl (k : Key) (hk : k ∈ c.support) : k.1 ∈ L := Finset.mem_image_of_mem _ hk
  have hp (p : Surface s) (hu : p ∈ core s) :
      part c L 0 p = 0 ∧ part c L 1 p * W 0 p = 0 := by
    have h₀ := he p hu
    have h₁ := he (A h p) hu
    rw [pieces c p L hl] at h₀
    rw [pieces c (A h p) L hl,on_deck h (hu 0)] at h₁
    change part c L 0 p + part c L 1 p * -W 0 p = 0 at h₁
    constructor
    · linear_combination (h₀ + h₁) / 2
    · linear_combination (h₀ - h₁) / 2
  have odd (p : Surface s) (hu : p ∈ core s) : part c L 1 p = 0 := by
    by_contra ht
    obtain ⟨q,hq,hq',hne⟩ := ((dense_free h p).and_eventually
      (((core_open _).eventually_mem hu).and ((part_cont hu c L 1).eventually_ne ht))).exists
    exact mul_ne_zero hne ((W_ne h (hq' 0)).mpr hq) (hp q hq').2
  ext k
  by_contra hn
  have hk := hl k (Finsupp.mem_support_iff.mpr hn)
  obtain ⟨a,j⟩ := k
  apply hn
  fin_cases j
  · exact mon_unique s L (fun a => c (a,0)) (fun p hu => (hp p hu).1) a hk
  · exact mon_unique s L (fun a => c (a,1)) odd a hk

theorem expansion_unique (h : Good s) {c d : Coeff}
    (he : ∀ p ∈ core s, expansion s c p = expansion s d p) : c = d := by
  apply sub_eq_zero.mp
  exact expansion_zero h _ fun p hp => by rw [map_sub,Pi.sub_apply,he p hp,sub_self]

end K3HermanRings.Double
end
