module
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.QuadraticAlgebra.BaseChange
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Dynamics.TopologicalEntropy.NetEntropy
public import Mathlib.Dynamics.Ergodic.Ergodic

/-!
# Dynamics on projective K3 surfaces. Herman rings

The main results are at the end of this file. All polynomials,
projective points, analytic charts, measures and entropy formulas
are given in terms of Mathlib. The good-locus tests are over ℂ.
The coefficients of both equations and of the deck maps are real.
-/

@[expose] public noncomputable section

namespace K3HermanRings

open Set Filter
open scoped Real Topology

/- Named witnesses for the numerals shared by the standalone statements
and the proof files. This keeps the names independent of the order in
which Lean extracts auxiliary proofs in a module. -/
namespace Numerals

attribute [local instance 2000] Zero.ofOfNat0

theorem two_ne : NeZero (2 : ℕ) := inferInstance
theorem two : Nat.AtLeastTwo 2 := inferInstance
theorem three : Nat.AtLeastTwo 3 := inferInstance
theorem four : Nat.AtLeastTwo 4 := inferInstance
theorem seven : Nat.AtLeastTwo 7 := inferInstance
theorem eight : Nat.AtLeastTwo 8 := inferInstance

attribute [scoped instance 2000] two_ne two three four seven eight

end Numerals

open scoped Numerals
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace
attribute [local instance 2000] NormedField.toNormedCommRing
attribute [local instance 2500] Real.normedCommRing

abbrev Phase := Fin 2 → ℝ
abbrev CPhase := Fin 2 → ℂ
abbrev Mode := Fin 2 → ℤ
abbrev TwoTorus := Fin 2 → AddCircle (1 : ℝ)
def cpx (x : Phase) : CPhase := fun i => x i
def tor (x : Phase) : TwoTorus := fun i => x i
def radians (a : Phase) : Phase := fun i => 2 * Real.pi * a i
def pairing (k : Mode) (a : Phase) : ℝ := ∑ i, (k i : ℝ) * a i
def AngleDC (γ : ℝ) (α : Phase) : Prop :=
  ∀ k : Mode, k ≠ 0 → ∀ j : ℤ,
    γ / ‖k‖ ^ 3 ≤ |pairing k α - (j : ℝ) * (2 * Real.pi)|
def annuli (r : ℝ) := {u : CPhase | ∀ i, Real.exp (-r) < ‖u i‖ ∧ ‖u i‖ < Real.exp r}
def core := {u : CPhase | ∀ i, ‖u i‖ = 1}

/-! ## Two real equations of multidegree (1,1,1,1) -/

abbrev Slot := Fin 5
abbrev Digit := Fin 2
abbrev Word := Slot → Digit
abbrev PairVec (K : Type) := Digit → K
abbrev Five (K : Type) := Slot → PairVec K
abbrev Tensor5 (K : Type) := Word → K
abbrev Param := Tensor5 ℝ

namespace Penteract

variable {K : Type} [CommRing K]

def contract (s : Tensor5 K) (x : Five K) : K :=
  ∑ w : Word, s w * ∏ i : Slot, x i (w i)
def Proper (x : Five K) : Prop := ∀ i, x i ≠ 0
def Critical (s : Tensor5 K) : Prop :=
  ∃ x : Five K, Proper x ∧ ∀ i : Slot, ∀ a : PairVec K, contract s (Function.update x i a) = 0
def RankZero (s : Tensor5 K) : Prop :=
  ∃ i j : Slot, i ≠ j ∧ ∃ x : Five K, Proper x ∧ ∀ a b : PairVec K,
    contract s (Function.update (Function.update x i a) j b) = 0
def baseChange (s : Param) : Tensor5 ℂ := fun w => s w
def Good (s : Param) : Prop := ¬ Critical (baseChange s) ∧ ¬ RankZero (baseChange s)
def relabel (s : Param) (σ : Equiv.Perm Slot) : Param := fun k => s (k ∘ σ.symm)
def row (d : Digit) (t : K) (i : Digit) : PairVec K :=
  fun j => if i = j then 1 else if i = d then t else 0

end Penteract
open Penteract

namespace Model

variable {K : Type} [CommRing K]

def basis (i : Digit) : PairVec K := Pi.single i 1
def form (s : Tensor5 K) (x y z w e : PairVec K) := contract s ![x,y,z,w,e]
def equations (s : Tensor5 K) (x y z w : PairVec K) : PairVec K :=
  fun j => form s x y z w (basis j)
def entries (t : ℝ) (i j : Digit) :=
  if i = j then -t else if i = 1 then (1:ℝ) else -1
def central (t : Phase) : Param := fun k =>
  if k 4 = 0 then entries 0 (k 0) (k 1) * entries (t 1) (k 2) (k 3)
  else entries (t 0) (k 0) (k 1) * entries 0 (k 2) (k 3)
def tune (a : Phase) : Phase := fun i => Real.tan (π * a i)
def frequency (t : Phase) : Phase := fun i => Real.arctan (t i) / π
def sn (z : ℂ) := Complex.sin (π * z)
def cs (z : ℂ) := Complex.cos (π * z)
def cayley (z : ℂ) : PairVec ℂ := ![cs z,sn z]

end Model
open Model

abbrev Vec := PairVec ℂ
abbrev PLine := Projectivization ℂ Vec
abbrev VPair := Digit → Vec
abbrev PPair := Digit → PLine
abbrev Ambient := PPair × PPair

namespace Projective

def det (v w : Vec) := v 0 * w 1 - v 1 * w 0
def point (v : Vec) : PLine :=
  if h : v ≠ 0 then Projectivization.mk ℂ v h else Classical.ofNonempty

/- This metric induces the quotient topology. All compatible metrics
give the same uniform structure on this compact Hausdorff space. -/
open TopologicalSpace
theorem lineHausdorff : T2Space PLine := by sorry
theorem lineSecondCountable : SecondCountableTopology PLine := by sorry
theorem lineCompact : CompactSpace PLine := by sorry
attribute [instance] lineHausdorff lineSecondCountable lineCompact
instance lineMetric : MetricSpace PLine := TopologicalSpace.metrizableSpaceMetric PLine
def Valid (v : VPair) := ∀ i, v i ≠ 0
def rep (x : PPair) : VPair := fun i => (x i).rep
def proj (v : VPair) : PPair := fun i => point (v i)
def conjugate (x : PLine) := point (star x.rep)
def conjPair (p : PPair) : PPair := fun i => conjugate (p i)
def lines (z : CPhase) : VPair := fun i => cayley (z i)
def dirs (z : CPhase) : PPair := proj (lines z)

end Projective
open Projective

def eqns (s : Param) (x y : VPair) : Vec :=
  equations (baseChange s) (x 0) (y 0) (x 1) (y 1)
def locus (s : Param) : Set Ambient := {p | eqns s (rep p.1) (rep p.2) = 0}
abbrev Surface (s : Param) := ↥(locus s)
def realLocus (s : Param) : Set (Surface s) :=
  {q | conjPair q.val.1 = q.val.1 ∧ conjPair q.val.2 = q.val.2}
instance measurableLine : MeasurableSpace PLine := borel _

/-! ## Regular maps over the reals and holomorphic coordinate charts -/


namespace Projective

abbrev Lift := VPair × VPair
inductive Poly : (Lift → ℂ) → Prop
  | const (a : ℝ) : Poly (fun _ => a)
  | fst (i j : Digit) : Poly (fun u => u.1 i j)
  | snd (i j : Digit) : Poly (fun u => u.2 i j)
  | add {f g} : Poly f → Poly g → Poly (fun u => f u + g u)
  | sub {f g} : Poly f → Poly g → Poly (fun u => f u - g u)
  | mul {f g} : Poly f → Poly g → Poly (fun u => f u * g u)
def PolyVec (f : Lift → Vec) := ∀ i, Poly (fun u => f u i)
def PolyPair (f : Lift → VPair) := ∀ i, PolyVec (fun u => f u i)
def PolyMap (f : Lift → Lift) := PolyPair (fun u => (f u).1) ∧ PolyPair (fun u => (f u).2)
def project (x : Lift) : Ambient := (proj x.1,proj x.2)
variable {s t : Param}
structure Represents (x : Lift) (p : Surface s) : Prop where
  first : Valid x.1
  second : Valid x.2
  eq : project x = p.val
def RegularMap (f : Surface s → Surface t) :=
  ∀ ⦃x : Lift⦄ ⦃p : Surface s⦄, Represents x p →
    ∃ (D : Lift → ℂ) (H : Lift → Lift), Poly D ∧ PolyMap H ∧ D x ≠ 0 ∧
      ∀ ⦃y : Lift⦄ ⦃q : Surface s⦄, Represents y q → D y ≠ 0 → Represents (H y) (f q)
def HolAt (j : CPhase → Surface s) (u : CPhase) :=
  ∃ g : CPhase → Lift, AnalyticAt ℂ g u ∧ ∀ᶠ z in 𝓝 u, Represents (g z) (j z)
def Reads (F : Surface s → CPhase) (p : Surface s) :=
  ∀ ⦃x : Lift⦄, Represents x p → ∃ g : Lift → CPhase, AnalyticAt ℂ g x ∧
    ∀ᶠ y in 𝓝 x, ∀ q, Represents y q → g y = F q
structure Chart (U : Set CPhase) (j : CPhase → Surface s) : Prop where
  domain : IsOpen U
  inj : InjOn j U
  analytic : ∀ u ∈ U, HolAt j u
  inverse : ∀ u ∈ U, ∃ F, Reads F (j u) ∧ F (j u) = u ∧ ∀ᶠ q in 𝓝 (j u), j (F q) = q

end Projective

namespace Residue

structure TwoForm (s : Param) where
  val : (CPhase → Surface s) → CPhase → ℂ
  hol : ∀ ⦃U j⦄, Chart U j → ∀ ⦃u⦄, u ∈ U → AnalyticAt ℂ (val j) u
  pull : ∀ ⦃U V j k u v⦄, Chart U j → Chart V k → u ∈ U → v ∈ V →
    ∀ g : CPhase → CPhase, AnalyticAt ℂ g v → g v = u → k =ᶠ[𝓝 v] j ∘ g →
      val k v = val j u * (fderiv ℂ g v).det

end Residue

/-! ## Smoothness in the four-factor and determinantal models -/


namespace Cover

abbrev System := Vec → Vec → Vec
def Transverse (w m : VPair) := ∀ i, det (w i) (m i) ≠ 0
def pencil (s : Param) (y : VPair) : System := fun x z => eqns s ![x,z] y
def quad (F : System) (x : Vec) := det (F x (basis 0)) (F x (basis 1))
abbrev Indices := Digit → Digit
variable {R : Type} [CommRing R]
def fixed (e : Indices) (y : PairVec R) (i : Digit) : PairVec R :=
  row (e i) (y i) (e i)
def infinityPt {R : Type} [CommRing R] (j : Fin 3) : PairVec R :=
  ![basis 0,basis 1,basis 0 + basis 1] j
def originPt {R : Type} [CommRing R] (j : Fin 3) : PairVec R :=
  ![basis 1,basis 0,basis 0] j
def combo (i : Fin 3) (r t : R) : PairVec R := r • originPt i + t • infinityPt i
variable [Algebra ℝ R]
def sectionPair (s : Param) (e : Indices) (y x z : PairVec R) : PairVec R :=
  equations (fun k => algebraMap ℝ R (s k)) x (fixed e y 0) z (fixed e y 1)

end Cover

namespace Geometry

open Cover
abbrev Four := CPhase × CPhase
structure PairFrame where
  x : VPair
  m : VPair
  good : Transverse x m

namespace PairFrame

variable (F : PairFrame)
def lift (t : Vec) : VPair := fun i => F.x i + t i • F.m i

end PairFrame
structure Frame where
  one : PairFrame
  two : PairFrame

namespace Frame

variable (F : Frame)
def lift (z : Four) : Lift := (F.one.lift z.1,F.two.lift z.2)
def param (z : Four) : Ambient := project (F.lift z)
def sectionAt (s : Param) (z : Four) := eqns s (F.one.lift z.1) (F.two.lift z.2)
variable (s : Param) (z : Four)
def J := fderiv ℂ (F.sectionAt s) z

end Frame

end Geometry

namespace Triple

open Cover Geometry
def eqn (s : Param) (x : Vec) (y : VPair) := quad (Cover.pencil s y) x
def equation (s : Param) (F : Frame) (z : Four) :=
  eqn s (F.one.lift z.1 0) (F.two.lift z.2)
def SmoothThree (s : Param) :=
  ∀ F : Frame, equation s F 0 = 0 → fderiv ℂ (equation s F) 0 ≠ 0
def SmoothFour (s : Param) :=
  ∀ F : Frame, F.sectionAt s 0 = 0 → Function.Surjective (F.J s 0)
def SmoothModels (s : Param) :=
  ∀ σ : Equiv.Perm Slot, SmoothThree (relabel s σ) ∧ SmoothFour (relabel s σ)

end Triple

/-! ## Affine coordinates and holomorphic forms -/


namespace Intersection

def affine (i : Digit) (p : PLine) : ℂ := p.rep (i+1) / p.rep i
theorem good_digit (p : PLine) : ∃ i, p.rep i ≠ 0 := Function.ne_iff.mp p.rep_ne_zero
def digit (p : PLine) := (good_digit p).choose

end Intersection

namespace Double

open Cover Intersection
variable {s : Param}
def U (s : Param) (e : Indices) : Set (Surface s) :=
  {p | ∀ i, (p.val.2 i).rep (e i) ≠ 0}
def Y (e : Indices) (p : Surface s) : Vec := fun i => affine (e i) (p.val.2 i)

end Double

namespace Algebraic

open Cover Intersection Double
variable {s : Param}
abbrev Axes := Digit ⊕ Digit
def axis (d : Indices) (p : PPair) : Vec := fun i => affine (d i) (p i)
def window (d : Indices) (p : PPair) := ∀ i, (p i).rep (d i) ≠ 0
def box (s : Param) (e d : Indices) : Set (Surface s) :=
  {p | p ∈ U s e ∧ window d p.val.1}
def coords (e d : Indices) (p : Surface s) : Axes → ℂ :=
  Sum.elim (axis d p.val.1) (Y e p)

end Algebraic

namespace Lattice

open scoped Matrix
abbrev Ax := Fin 4
def MT : Matrix Ax Ax ℝ := !![-1,-2,0,-2; 2,7,2,8; 0,-2,-1,-2; 2,8,2,7]
def growth : ℝ := 7 + 4 * √3

end Lattice

/-! ## Polarization, its products and the canonical volume -/


namespace Green

open K3HermanRings.Lattice
def q := growth⁻¹
def time (d : Bool) (n : ℕ) : ℤ := if d then n else -(n:ℤ)

end Green
attribute [local instance 2100] Complex.instFiniteDimensionalReal

namespace Calculus

abbrev Scalar := CPhase → ℂ
abbrev e (i : Digit) : CPhase := basis i
def d (g : Scalar) (i : Digit) (x : CPhase) := fderiv ℂ g x (e i)
def ham (g : Scalar) (x : CPhase) := d g 1 x • e 0 - d g 0 x • e 1
attribute [local instance 2100] CommCStarAlgebra.toNormedCommRing
attribute [local instance] NonUnitalCStarAlgebra.toNormedSpace
def density (w : ℂ) := ((1 + ‖w‖^2)^2)⁻¹
def jac (f g : Scalar) (x : CPhase) := fderiv ℂ f x (ham g x)
def cross (f g : Scalar) (x : CPhase) := density (f x) * density (g x) * ‖jac f g x‖^2

end Calculus

namespace Volume

open MeasureTheory Residue
variable {s : Param}
def Induced (η : TwoForm s) (μ : Measure (Surface s)) :=
  ∀ ⦃U j⦄, Chart U j → ∀ ⦃S⦄, MeasurableSet S → S ⊆ U →
    μ (j '' S) = ∫⁻ u in S, ENNReal.ofReal (‖η.val j u‖ ^ 2)
def Nonzero (η : TwoForm s) :=
  ∃ U j u, Chart U j ∧ u ∈ U ∧ η.val j u ≠ 0
def Charts (f : Surface s ≃ₜ Surface s) :=
  ∀ ⦃U j⦄, Chart U j → Chart U (f ∘ j)

end Volume

/-! ## Rotations and the two-sided Fatou set -/

def fatou {X : Type*} [MetricSpace X] (T : X ≃ₜ X) : Set X :=
  interior {x | EquicontinuousAt (fun n : ℤ => ⇑(T ^ n)) x}
attribute [local instance 2200] NormedField.toNormedCommRing

namespace Smoothing

open Geometry
def RegularReal (s : Param) :=
  ∀ q ∈ realLocus s, ∃ F : Frame, F.param 0 = q.val ∧ Function.Surjective (F.J s 0)
def Isotopic (d : TwoTorus ≃ₜ TwoTorus) :=
  ∃ L R : ℝ × Phase → Phase, ∀ r ∈ Icc (0:ℝ) 1, ∃ F : TwoTorus ≃ₜ TwoTorus,
    (r = 0 → F = Homeomorph.refl _) ∧ (r = 1 → F = d) ∧ ∀ x : Phase,
    AnalyticAt ℝ L (r,x) ∧ AnalyticAt ℝ R (r,x) ∧
    tor (L (r,x)) = F (tor x) ∧ tor (R (r,x)) = F.symm (tor x)
def turns (α : Phase) : Phase := fun i => α i / (2*π)
def disk (α₀ : Phase) (r : ℝ) :=
  {α : Phase | (α 0 - α₀ 0)^2 + (α 1 - α₀ 1)^2 < r^2}

end Smoothing
attribute [local instance 2300] CommCStarAlgebra.toNormedCommRing

namespace Paper

open MeasureTheory
open scoped ENNReal
variable {s : Param}

/-! ## Rank-two algebras on principal opens -/

abbrev BaseRing (d : MvPolynomial Digit ℝ) := Localization.Away d

def basePoint (d : MvPolynomial Digit ℝ) : PairVec (BaseRing d) :=
  algebraMap (MvPolynomial Digit ℝ) (BaseRing d) ∘ MvPolynomial.X

/-- In these coordinates the two projective factors are forced into
the indicated affine charts. The second affine coordinate is a linear
polynomial in the first, even for points over nonreduced rings. -/
def Presented (s : Param) (e : Digit → Digit) (i j : Fin 3) (d : MvPolynomial Digit ℝ) :=
  ∃ a b c f : BaseRing d,
    Module.Finite (BaseRing d) (QuadraticAlgebra (BaseRing d) a b) ∧
    Module.Free (BaseRing d) (QuadraticAlgebra (BaseRing d) a b) ∧
    Module.Flat (BaseRing d) (QuadraticAlgebra (BaseRing d) a b) ∧
    Nonempty (Module.Basis (Fin 2) (BaseRing d) (QuadraticAlgebra (BaseRing d) a b)) ∧
    ∀ (S : Type) [CommRing S] [Algebra (BaseRing d) S] [Algebra ℝ S] [IsScalarTower ℝ (BaseRing d) S],
    ∀ r t u v : S, IsCoprime r t → IsCoprime u v →
      (Cover.sectionPair s e (algebraMap (BaseRing d) S ∘ basePoint d)
        (Cover.combo i r t) (Cover.combo j u v) = 0 ↔
        let x := Ring.inverse r * t
        let y := Ring.inverse u * v
        IsUnit r ∧ IsUnit u ∧ x*x = a • (1:S) + b • x ∧ y = c • (1:S) + f • x)

/-! ## K3 surfaces -/

attribute [local instance] NonUnitalCStarAlgebra.toNormedSpace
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

/-! ## Four independent divisor classes -/

def coordinate (i : Fin 4) (p : Surface s) :=
  ![p.val.1 0,p.val.2 0,p.val.1 1,p.val.2 1] i

/-- The diagonal of ∂∂̄ in local coordinates. -/
def levi (F : CPhase → ℝ) (x v : CPhase) :=
  (fderiv ℝ (fderiv ℝ F) x v v +
    fderiv ℝ (fderiv ℝ F) x (Complex.I • v) (Complex.I • v)) / 4

def regularPotential (F : Surface s → ℝ) :=
  ∀ ⦃U j⦄, Chart U j → ∀ ⦃x⦄, x ∈ U → ContDiffAt ℝ 2 (F ∘ j) x

def affineAt (f : CPhase → PLine) (x : CPhase) :=
  Intersection.affine (Intersection.digit (f x)) ∘ f

def fs (f : CPhase → PLine) (x v : CPhase) :=
  levi (fun z => Real.log (1 + ‖affineAt f x z‖^2)) x v

/-- Independence of the Chern forms of the four pullbacks of O(1)
modulo global ∂∂̄ potentials. -/
def PicardBound (s : Param) :=
  ∀ (a : Fin 4 → ℝ) (F : Surface s → ℝ), regularPotential F →
    (∀ ⦃U j⦄, Chart U j → ∀ ⦃x⦄, x ∈ U → ∀ v,
      ∑ i, a i * fs (coordinate i ∘ j) x v = levi (F ∘ j) x v) → a = 0

/-- The columns express pullback by the two flips in sequence. -/
def Action (T : Surface s ≃ₜ Surface s) :=
  ∀ k : Fin 4, ∃ F : Surface s → ℝ, regularPotential F ∧
    ∀ ⦃U j⦄, Chart U j → ∀ ⦃x⦄, x ∈ U → ∀ v,
      fs (coordinate k ∘ T ∘ j) x v -
        ∑ i, Lattice.MT i k * fs (coordinate i ∘ j) x v = levi (F ∘ j) x v

/-! ## Green currents -/

def traceAt (T : Surface s ≃ₜ Surface s) (n : ℤ) (j : CPhase → Surface s) (v x : CPhase) :=
  ∑ i : Fin 4, fs (coordinate i ∘ (T ^ n) ∘ j) x v

/-- Test the normalized pullbacks on compactly supported C² functions
in all charts and all complex directions. -/
def GreenLimits (T : Surface s ≃ₜ Surface s) :=
  ∀ (d : Bool) (v : CPhase) (U K : Set CPhase) (j : CPhase → Surface s),
    Chart U j → IsCompact K → K ⊆ U →
      (MapsTo j K (fatou T) → TendstoUniformlyOn
        (fun n x => Green.q^n * traceAt T (Green.time d n) j v x) (fun _ => 0) atTop K) ∧
      ∀ φ : CPhase → ℝ, (∀ x ∈ K, ContDiffAt ℝ 2 φ x) → (∀ x ∈ U \ K, φ x = 0) →
        ∃ L : ℝ, Tendsto (fun n => Green.q^n *
          ∫ x in K, φ x * traceAt T (Green.time d n) j v x) atTop (𝓝 L) ∧
          ((∀ x ∈ K, 0 ≤ φ x) → 0 ≤ L) ∧ (MapsTo j K (fatou T) → L = 0)

/-! ## Two invariant probabilities -/

/-- Normalization of the volume read from any nonzero holomorphic two-form. -/
def Canonical (μ : Measure (Surface s)) :=
  IsProbabilityMeasure μ ∧ μ.IsOpenPosMeasure ∧
  (∀ η : Residue.TwoForm s, Volume.Nonzero η →
    (∃ m, Volume.Induced η m) ∧ ∀ m, Volume.Induced η m → (m univ)⁻¹ • m = μ) ∧
  ∀ f : Surface s ≃ₜ Surface s, Volume.Charts f.symm → MeasurePreserving f μ μ

/-- Shannon entropy of a countable partition given by a labelling. -/
def entropyOf {X ι : Type} [MeasurableSpace X] (μ : Measure X) (a : X → ι) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (Real.negMulLog (μ.real (a ⁻¹' {i})))

def ksEntropy {X : Type} [MeasurableSpace X] (T : X → X) (μ : Measure X) : ℝ≥0∞ :=
  ⨆ (a : X → ℕ) (_ : Measurable a) (_ : entropyOf μ a ≠ ∞),
    ⨅ n : ℕ, entropyOf μ (fun x (k : Fin (n+1)) => a (T^[k] x)) / (n + 1)

def Maximizes (T : Surface s ≃ₜ Surface s) (ν : ProbabilityMeasure (Surface s)) :=
  MeasurePreserving T ν ν ∧ (ksEntropy T ν : EReal) = Dynamics.coverEntropy T univ

def pullCoord (T : Surface s ≃ₜ Surface s) (n : ℤ) (j : CPhase → Surface s) (x : CPhase)
    (i : Fin 4) := affineAt (coordinate i ∘ (T ^ n) ∘ j) x

/-- In a chart, express the normalized product of pullbacks of the
polarization by the sum of squared Jacobians. -/
def Mixed (T : Surface s ≃ₜ Surface s) (ω : Residue.TwoForm s)
    (D : ℕ → ℕ → Surface s → ℝ) :=
  ∀ ⦃U j⦄, Chart U j → ∀ ⦃x⦄, x ∈ U → ∀ n m,
    ‖ω.val j x‖^2 * D n m (j x) = Green.q^m * ∑ l, Green.q^n * ∑ i,
      Calculus.cross (pullCoord T n j x i) (pullCoord T (-(m:ℤ)) j x l) x

/-- Both exponents tend to infinity independently. -/
def GreenProduct (T : Surface s ≃ₜ Surface s) (ν : ProbabilityMeasure (Surface s)) :=
  ∃ (ω : Residue.TwoForm s) (m : Measure (Surface s)) (D : ℕ → ℕ → Surface s → ℝ),
    (∀ ⦃U j⦄, Chart U j → ∀ ⦃x⦄, x ∈ U → ω.val j x ≠ 0) ∧
    Volume.Induced ω m ∧ Mixed T ω D ∧ (∀ n k, Continuous (D n k)) ∧
    ∀ A : C(Surface s,ℝ), Tendsto (fun b : ℕ × ℕ =>
      (∫ p, A p * D b.1 b.2 p ∂m) / (12 * π^2)) atTop (𝓝 (∫ p, A p ∂(ν : Measure (Surface s))))

/-! ## The real and complex rotation domains -/

def rotate (α : Phase) (u : CPhase) : CPhase :=
  fun i => u i * Complex.exp (Complex.I * α i)

def Domain (T : Surface s ≃ₜ Surface s) (r : ℝ) (α : Phase) (j : CPhase → Surface s) :=
  Chart (annuli r) j ∧ (∀ u ∈ annuli r, T (j u) = j (rotate α u)) ∧
  IsOpen (j '' annuli r) ∧ IsConnected (j '' annuli r) ∧ T ⁻¹' (j '' annuli r) = j '' annuli r ∧
  (∃ e : TwoTorus ≃ₜ ↥(j '' core), (∀ b, (e (tor b)).val = j (rotate (radians b) 1)) ∧
    ∀ x, T (e x).val = (e (x + tor (Smoothing.turns α))).val) ∧
  ∀ p ∈ j '' core, closure (range fun n : ℕ => T^[n] p) = j '' core

def RotationDomains (A T : Surface s ≃ₜ Surface s) (α : Phase) (r : ℝ)
    (j k : CPhase → Surface s) :=
  let W₀ := j '' annuli r
  let W₁ := k '' annuli r
  let M₀ := j '' core
  let M₁ := k '' core
  Domain T r α j ∧ Domain T r (-α) k ∧ k = A ∘ j ∧
  Disjoint W₀ W₁ ∧ Disjoint M₀ M₁ ∧ realLocus s = M₀ ∪ M₁ ∧
  {C | ∃ p ∈ realLocus s, connectedComponentIn (realLocus s) p = C} = {M₀,M₁} ∧
  (realLocus s).Nonempty ∧ realLocus s ⊆ W₀ ∪ W₁ ∧ W₀ ∪ W₁ ⊆ fatou T ∧
  (∀ p ∈ W₀ ∪ W₁, ∀ n : ℤ, n ≠ 0 → (T ^ n) p ≠ p) ∧
  (∀ p, ¬ DenseRange (fun n : ℤ => (T ^ n) p)) ∧
  ¬ Dense {p | ∃ n : ℤ, n ≠ 0 ∧ (T ^ n) p = p}

def Coupled (A T : Surface s ≃ₜ Surface s) (r : ℝ) (j k : CPhase → Surface s) :=
  (∀ p, A (T (A p)) = T.symm p) ∧
  A '' (j '' core) = k '' core ∧ A '' (j '' annuli r) = k '' annuli r ∧
  ¬ IsPreconnected (fatou T) ∧
  ∀ p ∈ j '' annuli r, ∀ q ∈ k '' annuli r,
    let U := connectedComponentIn (fatou T) p
    let V := connectedComponentIn (fatou T) q
    U ≠ V ∧ A '' U = V ∧ ∀ n : ℤ, (T ^ n) '' U = U ∧ (T ^ n) '' V = V

/-! ## The simultaneous conclusions -/

/-- The fibers determine the two deck involutions even at branch points. -/
def DeckPair (A B T : Surface s ≃ₜ Surface s) :=
  RegularMap A ∧ RegularMap B ∧ Function.Involutive A ∧ Function.Involutive B ∧
  (∀ p, {q : Surface s | q.val.2 = p.val.2} = {p,A p}) ∧
  (∀ p, {q : Surface s | q.val.1 = p.val.1} = {p,B p}) ∧
  (∀ p, T p = B (A p)) ∧ RegularMap T ∧ RegularMap T.symm ∧
  ∀ η : Residue.TwoForm s, ∀ ⦃U j⦄, Chart U j → ∀ ⦃x⦄, x ∈ U →
    η.val (A ∘ j) x = -η.val j x ∧ η.val (B ∘ j) x = -η.val j x ∧
      η.val (T ∘ j) x = η.val j x

def ComplexDynamics (T : Surface s ≃ₜ Surface s) :=
  Action T ∧ Dynamics.coverEntropy T univ = (Real.log (7 + 4 * √3) : EReal) ∧
  0 < Dynamics.coverEntropy T univ ∧ GreenLimits T ∧
  ∃ ν, GreenProduct T ν ∧ Maximizes T ν ∧ Disjoint (ν : Measure (Surface s)).support (fatou T)

def RealEntropy (T : Surface s ≃ₜ Surface s) :=
  Dynamics.coverEntropy T (realLocus s) = 0 ∧
  ∃ h : MapsTo T (realLocus s) (realLocus s),
    Dynamics.coverEntropy (h.restrict T (realLocus s) (realLocus s)) univ = 0

def Measures (T : Surface s ≃ₜ Surface s) (W₀ W₁ : Set (Surface s)) :=
  ∃ μ : Measure (Surface s), Canonical μ ∧ MeasurePreserving T μ μ ∧
    (0 < μ W₀ ∧ μ W₀ < 1) ∧ (0 < μ W₁ ∧ μ W₁ < 1) ∧ ¬ Ergodic T μ ∧
    ∀ ν, Maximizes T ν →
      let S := (ν : Measure (Surface s)).support
      Disjoint S (fatou T) ∧ Disjoint S (W₀ ∪ W₁) ∧ Disjoint S (realLocus s) ∧
        μ S < 1 ∧ 0 < μ Sᶜ

/-- All conclusions hold simultaneously, for a single parameter and the same automorphism. -/
def ExampleAt (s : Param) (α : Phase) (γ r : ℝ) :=
  Good s ∧ K3 s ∧ PicardBound s ∧ 0 < γ ∧ AngleDC γ α ∧ 0 < r ∧
  ∃ (A B T : Surface s ≃ₜ Surface s) (j k : CPhase → Surface s),
    DeckPair A B T ∧ ComplexDynamics T ∧ RealEntropy T ∧
    RotationDomains A T α r j k ∧ Coupled A T r j k ∧ Measures T (j '' annuli r) (k '' annuli r)

/-! ## Persistence of the two graphs -/

abbrev RealBase := {p : PPair // conjPair p = p}
abbrev AngleLift := (ℝ × Phase) × Phase → Phase

/-- One pair of analytic lifts for the graphs and one pair for the return
and its inverse, all defined on a common parameter neighborhood. -/
def Persists (v : Param) (t : Phase) :=
  ∃ (c : TwoTorus ≃ₜ RealBase) (L R : Bool → AngleLift) (H K : AngleLift),
    (∀ x, (c (tor x)).val = dirs (cpx x)) ∧
    ∃ δ > (0 : ℝ), ∀ w ∈ closure (Smoothing.disk t δ), ∀ l : ℝ, |l| ≤ δ →
      Smoothing.RegularReal (Model.central w + l • v) ∧
      ∃ g : Bool → TwoTorus ≃ₜ TwoTorus,
        (∀ x y, ((c x).val,(c y).val) ∈ locus (Model.central w + l • v) ↔ ∃ b, g b x = y) ∧
        (∀ x, g false x ≠ g true x) ∧
        (l = 0 → ∀ b x, g b x = x - (if b then tor (Model.frequency w) else 0)) ∧
        (∀ b x, AnalyticAt ℝ (L b) ((l,w),x) ∧ AnalyticAt ℝ (R b) ((l,w),x) ∧
          tor (L b ((l,w),x)) = g b (tor x) ∧ tor (R b ((l,w),x)) = (g b).symm (tor x)) ∧
        let f := (g false).trans (g true).symm
        Smoothing.Isotopic f ∧ ∀ x, AnalyticAt ℝ H ((l,w),x) ∧ AnalyticAt ℝ K ((l,w),x) ∧
          tor (H ((l,w),x)) = f (tor x) ∧ tor (K ((l,w),x)) = f.symm (tor x)

def SingularDynamics (t : Phase) :=
  let X := ↥(realLocus (Model.central t))
  (∃ F : Geometry.Frame, F.sectionAt (Model.central t) 0 = 0 ∧ F.J (Model.central t) 0 = 0) ∧
  ∃ (e : Bool × TwoTorus ≃ₜ X) (A B : X ≃ₜ X),
    Function.Involutive A ∧ Function.Involutive B ∧
    (∀ p, A p ≠ p ∧ B p ≠ p ∧ (A p).val.val.2 = p.val.val.2 ∧ (B p).val.val.1 = p.val.val.1) ∧
    ∀ b x, (A.trans B) (e (b,x)) =
      e (b,x + (if b then -tor (Model.frequency t) else tor (Model.frequency t)))

/-! ## Herman’s theorem in two dimensions -/

section
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace
attribute [local instance 2400] NormedField.toNormedCommRing NormedCommRing.toNormedRing
attribute [local instance 2700] Pi.normedRing
abbrev Field := CPhase → CPhase

def strip (r : ℝ) := {z : CPhase | ∀ i, |(z i).im| < r}

def PeriodicAnalytic (r : ℝ) (u : Field) :=
  DifferentiableOn ℂ u (strip r) ∧
  (∀ i : Fin 2, ∀ z ∈ strip r, u (z + Pi.single i 1) = u z) ∧
  (∀ z ∈ strip r, u (star z) = star (u z))

def Small (ρ ε : ℝ) (p : Field) :=
  PeriodicAnalytic (2*ρ) p ∧ ∀ z ∈ strip (2*ρ), ‖p z‖ ≤ ε

def Corrected (ρ : ℝ) (a : Phase) (p u : Field) (t : Phase) :=
  PeriodicAnalytic (ρ/2) u ∧ ∀ z ∈ strip (ρ/2),
    ‖u z‖ ≤ ρ/4 ∧ ‖fderiv ℂ u z‖ ≤ 1/8 ∧
    z + u z + p (z + u z) + cpx a = z + cpx a + u (z + cpx a) + cpx t

def NormalForm (ρ : ℝ) (a : Phase) :=
  ∃ ε > (0:ℝ), ∃ θ : Field → Phase,
    (∀ p, Small ρ ε p → ∃ u, Corrected ρ a p u (θ p)) ∧
    (∀ b, θ (fun _ => cpx b) = b) ∧
    ∀ p q δ, Small ρ ε p → Small ρ ε q → (∀ x, ‖q (cpx x) - p (cpx x)‖ ≤ δ) →
      ‖θ q - θ p‖ ≤ 2 * δ

def Adjustment (r : ℝ) (a : Phase) :=
  ∀ (p : ℝ × Phase → Field) (P : ℝ × Phase → Prop),
    (∀ᶠ y in 𝓝 ((0:ℝ),a), PeriodicAnalytic r (p y) ∧
      ∀ z ∈ strip r, ContinuousAt (fun w : (ℝ × Phase) × CPhase => p w.1 w.2) (y,z)) →
    (∀ᶠ b in 𝓝 a, ∀ z ∈ strip r, p (0,b) z = cpx (b-a)) →
    (∀ᶠ y in 𝓝 ((0:ℝ),a), P y) →
    ∃ ρ > (0:ℝ), 2*ρ < r ∧ ∀ᶠ l : ℝ in 𝓝 0, ∃ b, P (l,b) ∧
      ∃ u, Corrected ρ a (p (l,b)) u 0
end

/-! ## Smoothing with a prescribed rotation -/

/-- Arbitrarily small retunings work for all sufficiently small nonzero scales
of either sign. The annulus width is fixed before the scale is chosen. -/
def Prescribed (v : Param) (α : Phase) (γ : ℝ) :=
  ∀ V ∈ 𝓝 (Smoothing.turns α), ∃ r > (0:ℝ), ∀ᶠ l : ℝ in 𝓝[≠] 0,
    ∃ b ∈ V, ExampleAt (Model.central (Model.tune b) + l • v) α γ r

/-! ## The good locus, the K3 criterion and the general member -/

theorem detector :
    ∃ Δ : MvPolynomial Word ℝ, Δ ≠ 0 ∧ ∀ s : Param,
      (MvPolynomial.eval s Δ ≠ 0 ↔ Good s) ∧ (Good s ↔ Triple.SmoothModels s) := by sorry
section
attribute [local instance 2400] NormedField.toNormedCommRing

theorem double_cover (s : Param) (h : Good s) (σ : Equiv.Perm Slot) (p : PPair) :
    ∃ (e : Digit → Digit) (y : Vec) (i j : Fin 3) (d : MvPolynomial Digit ℝ),
      proj (Cover.fixed e y) = p ∧ MvPolynomial.aeval y d ≠ 0 ∧ Presented (relabel s σ) e i j d := by sorry
end

theorem nonsingular (h : Good s) : Nonsingular s := by sorry

theorem irregularity (h : Good s) : IrregularityZero s := by sorry

theorem k3 (h : Good s) : K3 s := by sorry

theorem picard_bound (h : Good s) : PicardBound s := by sorry

theorem family (s : Param) (h : Good s) :
    K3 s ∧ PicardBound s ∧ ∃ A B T : Surface s ≃ₜ Surface s,
      DeckPair A B T ∧ ComplexDynamics T ∧
        ∀ ν, Maximizes T ν → Disjoint (ν : Measure (Surface s)).support (fatou T) := by sorry

/-! ## The singular surface and smoothing in one direction -/

theorem singular_dynamics {t : Phase} (ht : ∀ i, t i ≠ 0) : SingularDynamics t := by sorry

theorem persistence (v : Param) {t : Phase} (ht : ∀ i, t i ≠ 0) : Persists v t := by sorry

end Paper
namespace Smoothing

theorem good_direction {B : Set Phase} (ho : IsOpen B) (hb : B.Nonempty) :
    ∃ v : Param, v ≠ 0 ∧ ∃ t : Phase, ∃ δ > (0:ℝ), closure (disk t δ) ⊆ B ∧
      ∀ x ∈ closure (disk t δ), ∀ l : ℝ, 0 < |l| → |l| < δ → Good (central x + l • v) := by sorry

end Smoothing
namespace Paper
open Smoothing

/-! ## KAM, calibration and adjustment of the phase -/

variable {r ρ γ : ℝ} {a : Phase}

theorem normal_form (hρ : 0 < ρ) (hu : ρ ≤ 1) (hg : 0 < γ)
    (hd : AngleDC (2*π*γ) (radians a)) : NormalForm ρ a := by sorry

theorem adjust (hr : 0 < r) (hg : 0 < γ)
    (hd : AngleDC (2*π*γ) (radians a)) : Adjustment r a := by sorry

/-! ## The main theorems and corollaries -/

theorem dense_angles (U : Set Phase) (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ α ∈ U, ∃ γ > (0:ℝ), AngleDC γ α := by sorry

theorem prescribed_rotation :
    ∃ v : Param, v ≠ 0 ∧ ∃ α₀ : Phase, ∃ δ > (0:ℝ), ∀ α ∈ disk α₀ δ,
      (∀ i, |α i| < π) ∧ ∀ γ > (0:ℝ), AngleDC γ α → Prescribed v α γ := by sorry

theorem real_main : ∃ s α γ r, ExampleAt s α γ r := by sorry

theorem complex_main :
    ∃ (s : Param) (T : Surface s ≃ₜ Surface s), K3 s ∧ RegularMap T ∧ RegularMap T.symm ∧
      0 < Dynamics.coverEntropy T univ ∧ (fatou T).Nonempty ∧
      ∃ (r γ : ℝ) (α : Phase) (j : CPhase → Surface s), 0 < r ∧ 0 < γ ∧ AngleDC γ α ∧
        Domain T r α j ∧ j '' annuli r ⊆ fatou T ∧
        (∀ p ∈ j '' annuli r, ∀ n : ℤ, n ≠ 0 → (T ^ n) p ≠ p) := by sorry

end Paper

end K3HermanRings
end
