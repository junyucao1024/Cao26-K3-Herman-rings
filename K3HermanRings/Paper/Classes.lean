module

public import K3HermanRings.Numerals
public import K3HermanRings.Paper.Geometry
import Mathlib.Tactic

/-! # Four hyperplane classes and their pullbacks -/

@[expose] public noncomputable section

open scoped K3HermanRings.Numerals

namespace K3HermanRings.Paper

open Projective Penteract Set Filter MeasureTheory
open scoped Topology Real ENNReal

variable {s : Param}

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

section Proofs

open Picard Intersection Calculus K3HermanRings.Lattice Deck

theorem levi_eq {F : CPhase → ℝ} {x : CPhase} (h : ContDiffAt ℝ 2 F x) (v : CPhase) :
    levi F x v = lap F x v := by
  simp only [lap,TauCeti.leviForm_apply_self h,TauCeti.hessianQuadraticForm_apply,Complex.ofReal_re]
  rfl

theorem coord_eq (i : Fin 4) : @coordinate s i = (H s i).val := by
  fin_cases i <;> rfl

theorem fs_eq (i : Fin 4) {j : CPhase → Surface s} {x : CPhase}
    (hj : HolAt j x) (v : CPhase) : fs (coordinate i ∘ j) x v = (H s i).normSq j x v := by
  rw [coord_eq]
  exact levi_eq ((H s i).phi_cd hj (digit_ne _)) _

theorem picard_bound (h : Good s) : PicardBound s := by
  intro a F hF he
  apply funext
  apply (Fintype.linearIndependent_iff.mp (Picard.independent h)) a
  have h0 : ∑ i, a i • fsForm (H s i) ∈ exactForms s := by
    refine ⟨F,hF,fun z => ?_⟩
    have hz := he z.hj z.hx z.v
    simp only [fs_eq _ (z.hj.analytic _ z.hx),levi_eq (hF z.hj z.hx)] at hz
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,fsForm] using hz
  simpa only [map_sum,map_smul,generator,c₁] using cl_exact h0

theorem action (h : Good s) : Action (T h) := by
  intro k
  have he : (pullData (f := T h) (T_regular h) (T_inv_regular h) (fsForm (H s k)) -
      ∑ i, MT i k • fsForm (H s i)) ∈ exactForms s := by
    rw [← Submodule.Quotient.eq]
    change act h (generator s k) = cl s _
    rw [map_sum,column]
    simp only [generator,c₁,map_smul]
  obtain ⟨F,hF,hv⟩ := he
  refine ⟨F,hF,?_⟩
  intro U j hj x hx v
  have hm := hv ⟨_,_,x,v,hj,hx⟩
  simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hm
  simp only [fs_eq _ (hj.analytic _ hx),fs_eq _ ((hj.analytic _ hx).post (T_regular h)),
    levi_eq (hF hj hx)]
  exact hm

end Proofs
end K3HermanRings.Paper
end
