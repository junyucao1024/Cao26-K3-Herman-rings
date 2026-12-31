module

public import K3HermanRings.Algebraic.Affine
import Mathlib.Tactic

/-! # Polynomial functions on a four-dimensional affine chart -/

@[expose] public noncomputable section

namespace K3HermanRings.Algebraic

open Projective Geometry Cover Model Penteract Deck Intersection Set Filter Cech MvPolynomial Double
open scoped Topology

 

def vec (z : Four) : Axes → ℂ := Sum.elim z.1 z.2

def PolynomialOn (f : Four → ℂ) := ∃ a : Cech.Poly Axes, ∀ z, aeval (vec z) a = f z

namespace PolynomialOn

variable {f g : Four → ℂ}

theorem const (a : ℂ) : PolynomialOn (fun _ => a) :=
  ⟨C a,fun _ => by simp⟩

theorem var (i : Axes) : PolynomialOn (fun z => vec z i) :=
  ⟨X i,fun _ => aeval_X _ _⟩

theorem add (hf : PolynomialOn f) (hg : PolynomialOn g) :
    PolynomialOn (fun z => f z + g z) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun z => by rw [map_add,ha,hb]⟩

theorem mul (hf : PolynomialOn f) (hg : PolynomialOn g) :
    PolynomialOn (fun z => f z * g z) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a*b,fun z => by rw [map_mul,ha,hb]⟩

theorem sum {ι : Type} (S : Finset ι) {F : ι → Four → ℂ} (h : ∀ i, PolynomialOn (F i)) :
    PolynomialOn (fun z => ∑ i ∈ S, F i z) := by
  choose a ha using h
  exact ⟨∑ i ∈ S, a i,fun z => by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => ha i z⟩

theorem prod {ι : Type} (S : Finset ι) {F : ι → Four → ℂ} (h : ∀ i, PolynomialOn (F i)) :
    PolynomialOn (fun z => ∏ i ∈ S, F i z) := by
  choose a ha using h
  exact ⟨∏ i ∈ S, a i,fun z => by rw [map_prod]; exact Finset.prod_congr rfl fun i _ => ha i z⟩

theorem one (F : PairFrame) (i j : Digit) : PolynomialOn (fun z => F.lift z.1 i j) :=
  (const _).add ((var (Sum.inl i)).mul (const _))

theorem two (F : PairFrame) (i j : Digit) : PolynomialOn (fun z => F.lift z.2 i j) :=
  (const _).add ((var (Sum.inr i)).mul (const _))

theorem pencil (s : Param) {y : Four → VPair} {x u : Four → Vec}
    (hy : ∀ i j, PolynomialOn (fun z => y z i j))
    (hx : ∀ i, PolynomialOn (fun z => x z i)) (hu : ∀ i, PolynomialOn (fun z => u z i))
    (j : Digit) : PolynomialOn (fun z => Cover.pencil s (y z) (x z) (u z) j) := by
  simp only [Cover.pencil,eqns_formula,Matrix.cons_val_zero,Matrix.cons_val_one]
  apply sum
  intro k
  exact (const _).mul (((((hx _).mul (hy _ _)).mul (hu _)).mul (hy _ _)).mul (const _))

end PolynomialOn

end K3HermanRings.Algebraic
end
