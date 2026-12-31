module

public import K3HermanRings.Double.Functions
import Mathlib.Tactic

/-! # Affine charts in the original product of four projective lines -/

@[expose] public noncomputable section

namespace K3HermanRings.Algebraic

open Projective Geometry Cover Model Penteract Deck Intersection Set Filter Cech MvPolynomial Double
open scoped Topology

variable {s : Param} {p : Surface s} {e b : Indices}

abbrev Axes := Digit ⊕ Digit

def axis (d : Indices) (p : PPair) : Vec := fun i => affine (d i) (p i)

def window (d : Indices) (p : PPair) := ∀ i, (p i).rep (d i) ≠ 0

theorem read_fixed (d : Indices) (y : Vec) :
    window d (proj (fixed d y)) ∧ axis d (proj (fixed d y)) = y := by
  refine ⟨fun i => (digit_iff (fixed_valid d y i) rfl).mpr (by simp [fixed_eq]),?_⟩
  funext i
  rw [axis,proj,affine_eq (fixed_valid d y i) rfl,fixed_eq,fixed_eq]
  simp

theorem base_eq {q : PPair} {d : Indices} (hq : window d q) :
    proj (fixed d (axis d q)) = q := by
  funext i
  have hf : fixed d (axis d q) i = normRep (d i) (q i) := by
    funext j
    rw [fixed_eq,normRep,Pi.smul_apply,smul_eq_mul,axis,affine,div_eq_inv_mul]
    split
    · next he => subst j; rw [inv_mul_cancel₀ (hq i)]
    next he => rw [show d i + 1 = j from (by decide : ∀ k l : Digit, k ≠ l → k+1=l) _ _ he]
  rw [proj,hf,normRep_eq (hq i)]

def box (s : Param) (e d : Indices) : Set (Surface s) :=
  {p | p ∈ U s e ∧ window d p.val.1}

def coords (e d : Indices) (p : Surface s) : Axes → ℂ :=
  Sum.elim (axis d p.val.1) (Y e p)

theorem equations_box {d : Indices} (hp : p ∈ box s e d) :
    eqns s (fixed d (axis d p.val.1)) (fixed e (Y e p)) = 0 :=
  (locus_iff _ (fixed_valid _ _) (fixed_valid _ _)).mp
    (by rw [base_eq hp.2,← read_base hp.1]; exact p.property)

def polyEq (s : Param) (e d : Indices) (i : Digit) : Cech.Poly Axes :=
  let z := fixed d (fun i => X (Sum.inl i))
  sectionPair s e (fun i => X (Sum.inr i)) (z 0) (z 1) i

theorem eval_poly (s : Param) (e d : Indices) (x : Axes → ℂ) (i : Digit) :
    aeval x (polyEq s e d i) =
      eqns s (fixed d (x ∘ Sum.inl)) (fixed e (x ∘ Sum.inr)) i := by
  let f := (aeval (R := ℂ) x).restrictScalars ℝ
  let z := fixed d (fun i => X (R := ℂ) (Sum.inl (β := Digit) i))
  have hz (l : Digit) : f ∘ z l = fixed d (x ∘ Sum.inl) l := by
    funext j
    by_cases h : d l = j <;> simp [f,z,fixed_eq,h]
  have ht := map_section f s e (fun i => X (Sum.inr i)) (z 0) (z 1)
  rw [hz,hz,show f ∘ (fun i => X (Sum.inr i)) = x ∘ Sum.inr from
    funext fun i => aeval_X x _] at ht
  exact congrFun ht i

def piece (s : Param) (e d : Indices) : Affine (Surface s) Axes where
  carrier := box s e d
  coord := coords e d
  closed := by
    intro x hx
    let w := x ∘ Sum.inl
    let y := x ∘ Sum.inr
    have he : eqns s (fixed d w) (fixed e y) = 0 := by
      funext i
      rw [← show _ = eqns s (fixed d w) (fixed e y) i from eval_poly s e d x i]
      exact hx _ fun p hp => by rw [eval_poly]; exact congrFun (equations_box hp) i
    let q : Surface s := ⟨_,(locus_iff _ (fixed_valid d w) (fixed_valid e y)).mpr he⟩
    refine ⟨q,⟨(read_fixed e y).1,(read_fixed d w).1⟩,?_⟩
    funext i
    cases i with
    | inl j => exact congrFun (read_fixed d w).2 j
    | inr j => exact congrFun (read_fixed e y).2 j

/-- Zariski opens relative to the two multilinear equations. -/
def IsZariskiOpen (V : Set (Surface s)) := ∀ e d, (piece s e d).Open V

/-- Locally a polynomial quotient in the four ordinary affine coordinates. -/
def IsRegular (f : Surface s → ℂ) (V : Set (Surface s)) :=
  ∀ e d, (piece s e d).Reg f V

end K3HermanRings.Algebraic
end
