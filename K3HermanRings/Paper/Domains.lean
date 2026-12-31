module

public import K3HermanRings.Paper.Geometry
public import K3HermanRings.Rotation.Coupling
public import K3HermanRings.Smoothing.Disk
import Mathlib.Tactic

/-! # Real tori, biholomorphic extensions and coupled Fatou components -/

@[expose] public noncomputable section

namespace K3HermanRings.Paper

open Projective Penteract Set Filter MeasureTheory
open scoped Topology Real ENNReal

variable {s : Param}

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

section Proofs

open Deck

theorem rotate_eq (a : Phase) (u : CPhase) : rotate (radians a) u = spin (tor a) u := by
  rw [spin,phaseExp_tor]
  funext i
  simp only [rotate,radians,Pi.mul_apply,wind,circleExp,cpx,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [show Complex.I * (2 * (π : ℂ) * a i) = a i * (2 * π * Complex.I) by ring]

theorem domain {T : Surface s ≃ₜ Surface s} {r γ : ℝ} {a : Phase} {j : CPhase → Surface s}
    (h : Linearizes T r (tor a) j) (ha : DC γ a) (hg : 0 < γ) :
    Domain T r (radians a) j := by
  refine ⟨h.chart,fun u hu => (h.step u hu).trans (congrArg j (rotate_eq a _).symm),
    h.chart.open_image,h.connected,h.preimage,⟨h.torus,?_,?_⟩,
    fun _ hp => h.minimal_on_core ha hg hp⟩
  · intro b
    rw [h.torus_val,rotate_eq,spin,one_mul]
  · rw [Smoothing.turns_radians]
    exact h.torus_conjugacy

theorem rotations (R : Realization) :
    RotationDomains (A R.good) R.action (radians R.a) R.r R.j₀ R.j₁ := by
  have hn : -radians R.a = radians (-R.a) := by ext; simp [radians]
  exact ⟨domain R.first R.dc R.positive,hn.symm ▸ domain R.second R.dc.neg R.positive,rfl,
    R.disjoint,R.real_disjoint,R.real_eq,R.all_components,R.real_nonempty,R.real_covered,
    R.domains_fatou,fun _ hp _ hn => R.no_period hp hn,R.no_dense_orbit,R.periodic_not_dense⟩

theorem coupled (R : Realization) : Coupled (A R.good) R.action R.r R.j₀ R.j₁ := by
  refine ⟨reverse R.good,R.swap_tori,R.swap_domains,R.fatou_disconnected,?_⟩
  intro p hp q hq
  dsimp only
  rw [R.fatou_component₀ hp,R.fatou_component₁ hq]
  exact ⟨R.distinct_components,R.swap_components,fun n => ⟨R.stable₀ n,R.stable₁ n⟩⟩

end Proofs
end K3HermanRings.Paper
end
