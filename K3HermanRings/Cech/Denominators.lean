module

public import K3HermanRings.Cech.Affine
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # Clearing denominators by the Nullstellensatz -/

@[expose] public noncomputable section

namespace K3HermanRings.Cech.Affine

open MvPolynomial Set

variable {M σ : Type} {A : Affine M σ} {U V : Set M} {f g : M → ℂ}

def clears (A : Affine M σ) (f : M → ℂ) (U : Set M) : Ideal (Poly σ) where
  carrier := {b | ∃ a : Poly σ, ∀ y ∈ U, f y * A.ev y b = A.ev y a}
  zero_mem' := ⟨0,fun _ _ => by simp⟩
  add_mem' := by
    rintro b d ⟨a,ha⟩ ⟨c,hc⟩
    exact ⟨a+c,fun y hy => by rw [map_add,map_add,mul_add,ha y hy,hc y hy]⟩
  smul_mem' := by
    rintro r b ⟨a,ha⟩
    exact ⟨r*a,fun y hy => by rw [smul_eq_mul,map_mul,map_mul,← ha y hy,mul_left_comm]⟩

/-- Multiplication by one more copy of b gives an equality even on the zeros of b. -/
theorem Reg.exists_denom (hf : A.Reg f U) (hs : U ⊆ A.carrier) {x : M} (hx : x ∈ U) :
    ∃ p ∈ A.clears f U, A.ev x p ≠ 0 := by
  obtain ⟨a,b,hb,he⟩ := hf x (hs hx) hx
  refine ⟨b*b,⟨a*b,?_⟩,by simp [hb]⟩
  intro y hy
  rw [map_mul,map_mul,← mul_assoc]
  by_cases hn : A.ev y b = 0
  · simp [hn]
  rw [he y ⟨hs hy,hn⟩ hy]

variable [Finite σ]

theorem Reg.clear {p : Poly σ} (hf : A.Reg f (A.D p)) :
    ∃ (n : ℕ) (a : Poly σ), ∀ y ∈ A.D p, f y * (A.ev y p)^n = A.ev y a := by
  have hr : p ∈ (A.clears f (A.D p)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ),mem_vanishingIdeal_iff]
    intro x hx
    rw [mem_zeroLocus_iff] at hx
    obtain ⟨y,hy,rfl⟩ := A.closed x fun a ha =>
      hx a ⟨0,fun z hz => by rw [ev,ha z hz.1,mul_zero,map_zero]⟩
    by_contra hn
    obtain ⟨q,hq,hne⟩ := hf.exists_denom (fun _ h => h.1) (show y ∈ A.D p from ⟨hy,hn⟩)
    exact hne (hx _ hq)
  obtain ⟨n,a,ha⟩ := Ideal.mem_radical_iff.mp hr
  exact ⟨n,a,fun y hy => by rw [← map_pow]; exact ha y hy⟩

theorem Reg.global (hf : A.Reg f A.carrier) :
    ∃ a : Poly σ, ∀ y ∈ A.carrier, f y = A.ev y a := by
  obtain ⟨n,a,ha⟩ := Reg.clear (p := 1) (show A.Reg f (A.D 1) by simpa)
  exact ⟨a,by simpa using ha⟩

end K3HermanRings.Cech.Affine
end
