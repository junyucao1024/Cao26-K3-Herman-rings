module

public import K3HermanRings.Cech.Refinement
public import K3HermanRings.Cech.Operations
import Mathlib.Tactic

/-! # Splitting a regular cocycle on a finite principal cover -/

@[expose] public noncomputable section

namespace K3HermanRings.Cech.Affine

open MvPolynomial Set

variable {M σ : Type} {A : Affine M σ}

variable {ι : Type*} {g : ι → Poly σ} {p q r : Poly σ} {f : M → ℂ}

theorem weighted {N n : ℕ} (hn : n < N)
    (he : ∀ x ∈ A.D (p*q), f x * (A.ev x (p*q))^n = A.ev x r) :
    A.Reg (fun x => (A.ev x p)^N * f x) (A.D q) := by
  refine (((Reg.poly A p (A.D q)).pow (N-n)).mul
    ((Reg.poly A r _).div ((Reg.poly A q _).pow n) (fun _ _ hx => pow_ne_zero _ hx.2))).congr ?_
  intro x hx hq
  by_cases hp : A.ev x p = 0
  · simp [hp,zero_pow (Nat.sub_pos_of_lt hn).ne',zero_pow (by omega : N ≠ 0)]
  have hh := he x (by rw [D_mul]; exact ⟨⟨hx,hp⟩,hq⟩)
  rw [← hh,map_mul,mul_pow,← mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero n hq.2),
    mul_comm (f x),← mul_assoc,← pow_add,Nat.sub_add_cancel hn.le]

variable [Fintype ι] [Finite σ] {F : ι → ι → M → ℂ}

theorem split_principal (hg : Ideal.span (range g) = ⊤)
    (hr : ∀ i j, A.Reg (F i j) (A.D (g i) ∩ A.D (g j)))
    (hc : ∀ i j k x, x ∈ A.D (g i) → x ∈ A.D (g j) → x ∈ A.D (g k) →
      F i j x + F j k x = F i k x) :
    ∃ b : ι → M → ℂ, (∀ i, A.Reg (b i) (A.D (g i))) ∧
      ∀ i j x, x ∈ A.D (g i) → x ∈ A.D (g j) → F i j x = b j x - b i x := by
  classical
  choose n r he using fun i j => Reg.clear (p := g i * g j)
    (by rw [D_mul]; exact hr i j)
  let N := (Finset.univ.sup fun i => Finset.univ.sup (n i)) + 1
  have hn (i j : ι) : n i j < N := Nat.lt_succ_of_le
    ((Finset.le_sup (f := n i) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun i => Finset.univ.sup (n i)) (Finset.mem_univ i)))
  obtain ⟨a,ha⟩ := partition (A := A) hg N
  refine ⟨fun j x => ∑ i, A.ev x (a i) * ((A.ev x (g i))^N * F i j x),?_,?_⟩
  · intro j
    exact Reg.sum (fun i x => A.ev x (a i) * ((A.ev x (g i))^N * F i j x)) _ fun i _ =>
      (Reg.poly A (a i) _).mul (weighted (hn i j) (he i j))
  intro j k x hj hk
  rw [← Finset.sum_sub_distrib]
  conv => lhs; rw [← one_mul (F j k x),← ha x,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hp : A.ev x (g i) = 0
  · simp [hp,N]
  rw [← hc i j k x ⟨hj.1,hp⟩ hj hk]
  ring

end K3HermanRings.Cech.Affine
end
