module

public import K3HermanRings.Projective.Pair
import Mathlib.Tactic

/-! # Segre minors and reconstruction over the standard projective opens -/

@[expose] public noncomputable section

namespace K3HermanRings.Segre.Multi

open Projective

variable {A : Type} [DecidableEq A] [Fintype A]

def pure (v : A → Vec) : ((A → Digit) → ℂ) := fun a => ∏ i, v i (a i)

def slice (z : ((A → Digit) → ℂ)) (a : (A → Digit)) (i : A) : Vec := fun j => z (Function.update a i j)

/-- Quadratic equations, one family for each flattening. -/
def minors (z : ((A → Digit) → ℂ)) := ∀ (a b : (A → Digit)) (i : A),
  z a * z b = slice z a i (b i) * slice z b i (a i)

def rest (v : A → Vec) (a : (A → Digit)) (i : A) :=
  ∏ k ∈ Finset.univ.erase i, v k (a k)

theorem pure_val (v : A → Vec) (a : (A → Digit)) (i : A) :
    pure v a = rest v a i * v i (a i) :=
  (Finset.prod_erase_mul _ _ (Finset.mem_univ _)).symm

theorem slice_val (v : A → Vec) (a : (A → Digit)) (i : A) :
    slice (pure v) a i = rest v a i • v i := by
  funext j
  rw [slice,pure_val v _ i,Function.update_self,Pi.smul_apply,smul_eq_mul]
  congr 1
  exact Finset.prod_congr rfl fun k hk =>
    by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]

theorem pure_minors (v : A → Vec) : minors (pure v) := by
  intro a b i
  rw [pure_val v a i,pure_val v b i,slice_val,slice_val,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul]
  ring

omit [DecidableEq A] in
theorem pure_ne {v : A → Vec} (hv : ∀ i, v i ≠ 0) : pure v ≠ 0 := by
  choose a ha using fun i => Function.ne_iff.mp (hv i)
  exact fun he => (Finset.prod_ne_zero_iff.mpr fun i _ => ha i) (congrFun he a)

omit [Fintype A] in
theorem recover_factors {z : ((A → Digit) → ℂ)} {a : (A → Digit)} (ha : z a ≠ 0) :
    ∀ i, slice z a i ≠ 0 :=
  fun i => rep_ne (i := a i) (by rw [slice,Function.update_eq_self]; exact ha)

omit [Fintype A] in
theorem replace {z : ((A → Digit) → ℂ)} (hm : minors z) (a b : (A → Digit)) (S : Finset A) :
    z (S.piecewise b a) * z a ^ S.card = z a * ∏ i ∈ S, slice z a i (b i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let w := (insert i S).piecewise b a
    have he : Function.update w i (a i) = S.piecewise b a := by
      funext j
      by_cases hj : j = i
      · subst j; simp [hi]
      simp [w,hj,Finset.piecewise]
    have hh := hm w a i
    rw [slice,he,show w i = b i by simp [w]] at hh
    rw [Finset.card_insert_of_notMem hi,pow_succ',← mul_assoc,hh,Finset.prod_insert hi]
    linear_combination (slice z a i (b i)) * ih

theorem reconstruct {z : (A → Digit) → ℂ} (hm : minors z) {a : A → Digit}
    (ha : z a ≠ 0) (n : ℕ) (hn : Fintype.card A = n+1) :
    pure (slice z a) = (z a ^ n) • z := by
  funext b
  have ht := replace hm a b Finset.univ
  simp only [show Finset.univ.piecewise b a = b from funext fun i => by simp,
    Finset.card_univ,hn] at ht
  apply mul_left_cancel₀ ha
  rw [pure,← ht,Pi.smul_apply,smul_eq_mul]
  ring

omit [Fintype A] in
theorem homogeneous {z : ((A → Digit) → ℂ)} (hm : minors z) (c : ℂ) : minors (c • z) := by
  intro a b i
  simp only [slice,Pi.smul_apply,smul_eq_mul,mul_mul_mul_comm c _ c]
  rw [hm a b i]; rfl

end K3HermanRings.Segre.Multi
end
