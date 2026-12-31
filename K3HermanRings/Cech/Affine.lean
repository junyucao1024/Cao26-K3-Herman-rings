module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Affine charts on complex points -/

@[expose] public noncomputable section

namespace K3HermanRings.Cech

open MvPolynomial Set

abbrev Poly (σ : Type) := MvPolynomial σ ℂ

/-- A polynomial parametrization of a chart by a closed affine locus.
The last condition expresses Zariski closedness of the coordinate image. -/
structure Affine (M σ : Type) where
  carrier : Set M
  coord : M → σ → ℂ
  closed : ∀ x : σ → ℂ, (∀ p : Poly σ, (∀ y ∈ carrier, aeval (coord y) p = 0) →
    aeval x p = 0) → ∃ y ∈ carrier, coord y = x

namespace Affine

variable {M σ : Type} (A : Affine M σ)

def ev (x : M) := aeval (R := ℂ) (A.coord x)

def D (p : Poly σ) : Set M := {x | x ∈ A.carrier ∧ A.ev x p ≠ 0}

@[simp] theorem D_one : A.D 1 = A.carrier := by ext; simp [D]

theorem D_mul (p q : Poly σ) : A.D (p*q) = A.D p ∩ A.D q := by
  ext x
  simp [D,not_or,and_assoc,and_left_comm]

def Open (U : Set M) := ∀ x ∈ A.carrier, x ∈ U → ∃ p, x ∈ A.D p ∧ A.D p ⊆ U

/-- A germ of an ordinary polynomial quotient. -/
def Reg (f : M → ℂ) (U : Set M) := ∀ x ∈ A.carrier, x ∈ U →
  ∃ a b : Poly σ, A.ev x b ≠ 0 ∧ ∀ y ∈ A.D b, y ∈ U → f y * A.ev y b = A.ev y a

variable {A} {U V : Set M} {f g : M → ℂ}

theorem Open.principal (A : Affine M σ) (a : Poly σ) : A.Open (A.D a) :=
  fun _ _ hx => ⟨a,hx,Subset.rfl⟩

theorem Open.inter (h : A.Open U) (k : A.Open V) : A.Open (U ∩ V) := by
  intro x hx hp
  obtain ⟨a,ha,ha'⟩ := h x hx hp.1
  obtain ⟨b,hb,hb'⟩ := k x hx hp.2
  exact ⟨a*b,by rw [D_mul]; exact ⟨ha,hb⟩,by rw [D_mul]; exact inter_subset_inter ha' hb'⟩

theorem Reg.mono (h : A.Reg f U) (hs : V ⊆ U) : A.Reg f V := by
  intro x hx hv
  obtain ⟨a,b,hb,he⟩ := h x hx (hs hv)
  exact ⟨a,b,hb,fun y hy hy' => he y hy (hs hy')⟩

theorem Reg.congr (h : A.Reg f U) (he : ∀ x ∈ A.carrier, x ∈ U → f x = g x) :
    A.Reg g U := by
  intro x hx hu
  obtain ⟨a,b,hb,hf⟩ := h x hx hu
  exact ⟨a,b,hb,fun y hy hy' => by rw [← he y hy.1 hy',hf y hy hy']⟩

theorem Reg.local (h : ∀ x ∈ A.carrier, x ∈ U → ∃ V, A.Open V ∧ x ∈ V ∧ A.Reg f (U ∩ V)) :
    A.Reg f U := by
  intro x hx hu
  obtain ⟨_,ho,hv,hr⟩ := h x hx hu
  obtain ⟨c,hc,hc'⟩ := ho x hx hv
  obtain ⟨a,b,hb,he⟩ := hr x hx ⟨hu,hv⟩
  refine ⟨a*c,b*c,by rw [map_mul]; exact mul_ne_zero hb hc.2,?_⟩
  intro y hy hy'
  rw [D_mul] at hy
  rw [map_mul,map_mul,← mul_assoc,he y hy.1 ⟨hy',hc' hy.2⟩]

theorem Reg.poly (A : Affine M σ) (a : Poly σ) (U : Set M) :
    A.Reg (fun x => A.ev x a) U :=
  fun _ _ _ => ⟨a,1,by simp,fun _ _ _ => by simp⟩

theorem Reg.const (A : Affine M σ) (c : ℂ) (U : Set M) : A.Reg (fun _ => c) U :=
  (Reg.poly A (C c) U).congr fun _ _ _ => by simp [ev]

end Affine

end K3HermanRings.Cech
end
