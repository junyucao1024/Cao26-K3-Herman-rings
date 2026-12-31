module

public import K3HermanRings.Double.Laurent
import Mathlib.Tactic

/-! # The weight shift of the trace-zero summand -/

@[expose] public noncomputable section

namespace K3HermanRings.Double

open Projective Geometry Cover Model Penteract Deck Intersection Set Filter Cech MvPolynomial
open scoped Topology

variable {s : Param} {p : Surface s} {e b : Indices}

def turn (e : Indices) (k : Key) : Key :=
  (fun i => if e i = 0 then k.1 i else -k.1 i - 2 * (k.2.val : ℤ),k.2)

@[simp] theorem turn_twice (e : Indices) (k : Key) : turn e (turn e k) = k := by
  refine Prod.ext (funext fun i => ?_) rfl
  simp only [turn]
  split <;> ring

def allowed (e b : Indices) (k : Key) := ∀ i, e i = b i → 0 ≤ (turn e k).1 i

def localTerm (e : Indices) (k : Key) (p : Surface s) :=
  mon k.1 (Y e p) * W e p ^ k.2.val

theorem turn_factor (hp : p ∈ core s) (e : Indices) (i : Digit) (k : Key) :
    (Y 0 p i)^((turn e k).1 i) = (Y e p i)^(k.1 i) *
      (((denom 0 e (Y 0 p) i)⁻¹)^2)^k.2.val := by
  have hn := Y_ne hp 0 i
  rw [Y_change 0 e p i]
  by_cases he : e i = 0
  · simp [turn,denom,he]
  have hn' : (0 : Indices) i ≠ e i := Ne.symm he
  simp only [turn,ite_eq_right he,ite_eq_right hn',denom]
  rw [sub_eq_add_neg,zpow_add₀ hn,zpow_neg,zpow_neg,inv_zpow,
    zpow_mul,zpow_natCast,zpow_two,inv_pow,inv_pow,sq]

theorem change_term (hp : p ∈ core s) (e : Indices) (k : Key) :
    term s (turn e k) p = localTerm e k p := by
  rw [term,localTerm,mon,mon,turn_factor hp e 0,turn_factor hp e 1,
    W_change (hp 0) (hp e)]
  simp only [turn,mul_pow]
  ring

theorem reg_term (h : Good s) {k : Key} (ha : allowed e e k) :
    (chart h e).Reg (localTerm e (turn e k)) (U s e) := by
  have ht (i : Digit) : (chart h e).Reg
      (fun x => Y e x i ^ ((turn e k).1 i)) (U s e) :=
    ((regY h e i _).pow ((turn e k).1 i).toNat).congr
      fun x _ _ => by rw [← zpow_natCast,Int.toNat_of_nonneg (ha i rfl)]
  exact ((ht 0).mul (ht 1)).mul ((regW h e _).pow k.2.val)

def supported (e b : Indices) (c : Coeff) : Prop := ∀ k, c k ≠ 0 → allowed e b k

def realizeSum (e : Indices) (c : Coeff) (p : Surface s) :=
  ∑ k ∈ c.support, c k * localTerm e (turn e k) p

theorem reg_sum (h : Good s) {c : Coeff} (hc : supported e e c) :
    Regular h (realizeSum e c) (U s e) := by
  apply regular_chart
  exact Cech.Affine.Reg.sum (fun k p => c k * localTerm e (turn e k) p) _ fun k hk =>
    (Cech.Affine.Reg.const _ _ _).mul (reg_term h (hc k (Finsupp.mem_support_iff.mp hk)))

theorem sum_value (hp : p ∈ core s) (e : Indices) (c : Coeff) :
    realizeSum e c p = expansion s c p := by
  rw [expansion,Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pi.smul_apply,smul_eq_mul,← change_term hp,turn_twice]

end K3HermanRings.Double
end
