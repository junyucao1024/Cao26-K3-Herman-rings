module

public import K3HermanRings.Cech.Denominators
import Mathlib.Tactic

/-! # A finite principal refinement with polynomial partitions of unity -/

@[expose] public noncomputable section

namespace K3HermanRings.Cech.Affine

open MvPolynomial Set

variable {M σ : Type} {A : Affine M σ}

variable {ι : Type*} {U : ι → Set M} {g : ι → Poly σ}

theorem partition [Fintype ι] (hg : Ideal.span (range g) = ⊤) (n : ℕ) :
    ∃ a : ι → Poly σ, ∀ x, ∑ i, A.ev x (a i) * (A.ev x (g i))^n = 1 := by
  have ht : Ideal.span (range fun i => (g i)^n) = ⊤ := by
    simpa [← Set.range_comp,Function.comp_def] using Ideal.span_pow_eq_top _ hg n
  obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp ((Ideal.eq_top_iff_one _).mp ht)
  refine ⟨a,fun x => ?_⟩
  simpa using congrArg (A.ev x) ha

theorem principal_cover [Fintype ι] (hg : Ideal.span (range g) = ⊤) {x : M}
    (hx : x ∈ A.carrier) : ∃ i, x ∈ A.D (g i) := by
  obtain ⟨a,ha⟩ := partition (A := A) hg 1
  by_contra! h
  have hz (i : ι) : A.ev x (g i) = 0 := by_contra fun hn => h i ⟨hx,hn⟩
  simpa [hz] using ha x

variable [Finite σ] [Nonempty ι]

theorem refine_cover (ho : ∀ i, A.Open (U i)) (hc : ∀ x ∈ A.carrier, ∃ i, x ∈ U i) :
    ∃ (J : Type) (_ : Fintype J) (b : J → ι) (p : J → Poly σ),
      Ideal.span (range p) = ⊤ ∧ ∀ j, A.D (p j) ⊆ U (b j) := by
  classical
  let S : Set (Poly σ) := {p | ∃ i, A.D p ⊆ U i}
  have ht : Ideal.span S = ⊤ := by
    rw [← Ideal.radical_eq_top,Ideal.eq_top_iff_one,
      ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ),mem_vanishingIdeal_iff,zeroLocus_span]
    intro x hx
    obtain ⟨y,hy,rfl⟩ := A.closed x fun p hp => hx p ⟨Classical.arbitrary ι,
      fun z hz => False.elim (hz.2 (hp z hz.1))⟩
    obtain ⟨i,hi⟩ := hc y hy
    obtain ⟨p,hp,hp'⟩ := ho i y hy hi
    exact (hp.2 (hx p ⟨i,hp'⟩)).elim
  obtain ⟨t,hs,hm⟩ := Submodule.mem_span_finite_of_mem_span ((Ideal.eq_top_iff_one _).mp ht)
  choose b hb using fun j : t => (show ∃ i, A.D j.val ⊆ U i from hs j.property)
  exact ⟨t,inferInstance,b,Subtype.val,by
    rw [Subtype.range_val,Ideal.eq_top_iff_one]
    exact hm,hb⟩

end K3HermanRings.Cech.Affine
end
