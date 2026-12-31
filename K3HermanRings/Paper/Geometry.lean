module

public import K3HermanRings.Algebraic.Adjunction
public import K3HermanRings.Picard.Action
public import K3HermanRings.Residue.Forms
public import K3HermanRings.Dynamics.Volume
import Mathlib.Tactic

/-! # K3 in the sixteen affine charts -/

@[expose] public noncomputable section

namespace K3HermanRings.Paper

open Projective Penteract Set Filter MeasureTheory
open scoped Topology Real ENNReal

variable {s : Param}

/-- The two dehomogenized equations of multidegree (1,1,1,1). -/
def localEq (s : Param) (d e : Digit → Digit) (z : Vec × Vec) :=
  eqns s (Cover.fixed d z.1) (Cover.fixed e z.2)

def Nonsingular (s : Param) :=
  ∀ d e z, localEq s d e z = 0 → Function.Surjective (fderiv ℂ (localEq s d e) z)

abbrev Poly4 := MvPolynomial (Digit ⊕ Digit) ℂ

def principal (s : Param) (e d : Digit → Digit) (b : Poly4) :=
  {p : Surface s | p ∈ Algebraic.box s e d ∧ MvPolynomial.aeval (Algebraic.coords e d p) b ≠ 0}

def ZOpen (V : Set (Surface s)) :=
  ∀ e d, ∀ p ∈ Algebraic.box s e d, p ∈ V →
    ∃ b, p ∈ principal s e d b ∧ principal s e d b ⊆ V

def Regular (f : Surface s → ℂ) (V : Set (Surface s)) :=
  ∀ e d, ∀ p ∈ Algebraic.box s e d, p ∈ V →
    ∃ a b : Poly4, MvPolynomial.aeval (Algebraic.coords e d p) b ≠ 0 ∧
      ∀ q ∈ principal s e d b, q ∈ V →
        f q * MvPolynomial.aeval (Algebraic.coords e d q) b =
          MvPolynomial.aeval (Algebraic.coords e d q) a

/-- Every regular additive one-cocycle on every Zariski open cover splits. -/
def IrregularityZero (s : Param) :=
  ∀ (ι : Type) (V : ι → Set (Surface s)),
    (∀ i, ZOpen (V i)) → (∀ p, ∃ i, p ∈ V i) →
    ∀ F : ι → ι → Surface s → ℂ,
      (∀ i j, Regular (F i j) (V i ∩ V j)) →
      (∀ i j k p, p ∈ V i → p ∈ V j → p ∈ V k → F i j p + F j k p = F i k p) →
      ∃ b : ι → Surface s → ℂ, (∀ i, Regular (b i) (V i)) ∧
        ∀ i j p, p ∈ V i → p ∈ V j → F i j p = b j p - b i p

/-- Projectivity is explicit in the multihomogeneous equations in four projective lines. -/
def K3 (s : Param) :=
  Nonsingular s ∧ CompactSpace (Surface s) ∧ ConnectedSpace (Surface s) ∧
  (∀ p : Surface s, ∃ (U : Set CPhase) (j : CPhase → Surface s) (x : CPhase), x ∈ U ∧ Chart U j ∧ j x = p) ∧
  IrregularityZero s ∧
  ∃ ω : Residue.TwoForm s, (∀ ⦃U j⦄, Chart U j → ∀ ⦃x⦄, x ∈ U → ω.val j x ≠ 0) ∧
    ∀ η : Residue.TwoForm s, ∃! c : ℂ, ∀ ⦃U j⦄, Chart U j →
      ∀ ⦃x⦄, x ∈ U → η.val j x = c * ω.val j x

section Proofs

open Algebraic Geometry

theorem nonsingular (h : Good s) : Nonsingular s := by
  intro d e z
  have hf : localEq s d e = (standard e d).sectionAt s := by
    funext u
    simp only [localEq,standard,Frame.sectionAt,standard_lift]
  rw [hf]
  exact fun hz => Frame.full_rank _ h hz

theorem irregularity (h : Good s) : IrregularityZero s :=
  fun _ V ho hc F hr he => h1_structure h V ho hc F hr he

theorem k3 (h : Good s) : K3 s :=
  ⟨nonsingular h,inferInstance,connected h,atlas h,irregularity h,Residue.canonical h,
   fun _ _ hj _ hx => Residue.nonvanishing h hj hx,fun η => η.scalar h⟩

end Proofs
end K3HermanRings.Paper
end
