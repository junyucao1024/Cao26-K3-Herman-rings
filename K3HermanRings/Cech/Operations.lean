module

public import K3HermanRings.Cech.Affine
import Mathlib.Tactic

/-! # Operations on local polynomial quotients -/

@[expose] public noncomputable section

namespace K3HermanRings.Cech.Affine

open MvPolynomial Set

variable {M σ : Type} {A : Affine M σ} {U V : Set M} {f g : M → ℂ}

theorem Reg.add (hf : A.Reg f U) (hg : A.Reg g U) : A.Reg (fun x => f x + g x) U := by
  intro x hx hu
  obtain ⟨a,b,hb,he⟩ := hf x hx hu
  obtain ⟨c,d,hd,hc⟩ := hg x hx hu
  refine ⟨a*d+c*b,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,?_⟩
  intro y hy hy'
  rw [D_mul] at hy
  rw [map_mul,map_add,map_mul,map_mul,← he y hy.1 hy',← hc y hy.2 hy']
  ring

theorem Reg.mul (hf : A.Reg f U) (hg : A.Reg g U) : A.Reg (fun x => f x * g x) U := by
  intro x hx hu
  obtain ⟨a,b,hb,he⟩ := hf x hx hu
  obtain ⟨c,d,hd,hc⟩ := hg x hx hu
  refine ⟨a*c,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,?_⟩
  intro y hy hy'
  rw [D_mul] at hy
  rw [map_mul,map_mul,← he y hy.1 hy',← hc y hy.2 hy',mul_mul_mul_comm]

theorem Reg.neg (hf : A.Reg f U) : A.Reg (fun x => -f x) U := by
  simpa using (Reg.const A (-1) U).mul hf

theorem Reg.sub (hf : A.Reg f U) (hg : A.Reg g U) : A.Reg (fun x => f x - g x) U := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Reg.pow (hf : A.Reg f U) (n : ℕ) : A.Reg (fun x => f x ^ n) U := by
  induction n with
  | zero => simpa using Reg.const A 1 U
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem Reg.inv (hf : A.Reg f U) (hn : ∀ x ∈ A.carrier, x ∈ U → f x ≠ 0) :
    A.Reg (fun x => (f x)⁻¹) U := by
  intro x hx hu
  obtain ⟨a,b,hb,he⟩ := hf x hx hu
  refine ⟨b*b,a*b,by rw [map_mul,← he x ⟨hx,hb⟩ hu]; exact mul_ne_zero (mul_ne_zero (hn x hx hu) hb) hb,?_⟩
  intro y hy hy'
  rw [D_mul] at hy
  rw [map_mul,map_mul,← he y hy.2 hy',mul_assoc,
    inv_mul_cancel_left₀ (hn _ hy.1.1 hy')]

theorem Reg.div (hf : A.Reg f U) (hg : A.Reg g U) (hn : ∀ x ∈ A.carrier, x ∈ U → g x ≠ 0) :
    A.Reg (fun x => f x / g x) U := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hn)

theorem Reg.sum {ι : Type*} (F : ι → M → ℂ) (S : Finset ι)
    (h : ∀ i ∈ S, A.Reg (F i) U) : A.Reg (fun x => ∑ i ∈ S, F i x) U := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Reg.const A 0 U
  | @insert i S hi ih =>
    simp only [Finset.mem_insert,forall_eq_or_imp] at h
    simpa [Finset.sum_insert hi] using h.1.add (ih h.2)

theorem Reg.comp {τ : Type} (a : M → τ → ℂ)
    (h : ∀ i, A.Reg (fun x => a x i) U) (p : Poly τ) :
    A.Reg (fun x => aeval (a x) p) U := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using Reg.const A c U
  | add p q ih ik => simpa only [map_add] using ih.add ik
  | mul_X p i ih => simpa only [map_mul,aeval_X] using ih.mul (h i)

theorem Reg.nonzero (hf : A.Reg f U) (ho : A.Open U) : A.Open (U ∩ {x | f x ≠ 0}) := by
  intro x hx hu
  obtain ⟨a,b,hb,he⟩ := hf x hx hu.1
  obtain ⟨c,hc,hc'⟩ := ho x hx hu.1
  refine ⟨a*b*c,?_,?_⟩
  · rw [D_mul,D_mul]
    exact ⟨⟨⟨hx,by rw [← he x ⟨hx,hb⟩ hu.1]; exact mul_ne_zero hu.2 hb⟩,hx,hb⟩,hc⟩
  intro y hy
  rw [D_mul,D_mul] at hy
  exact ⟨hc' hy.2,fun hh => hy.1.1.2
    (by rw [← he y hy.1.2 (hc' hy.2),hh,zero_mul])⟩

end K3HermanRings.Cech.Affine
end
