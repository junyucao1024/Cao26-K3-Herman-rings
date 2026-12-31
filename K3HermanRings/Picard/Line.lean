module

public import K3HermanRings.Picard.Potentials
public import K3HermanRings.Algebraic.Holomorphic
import Mathlib.Tactic

/-! # Algebraic line bundles by transition cocycles -/

@[expose] public noncomputable section

namespace K3HermanRings.Picard

open Projective Geometry Cover Model Penteract Deck Intersection Pencil Set Filter Calculus MeasureTheory
  K3HermanRings.Lattice Residue Volume
open scoped Topology Real ContDiff

variable {s : Param} {p : Surface s}

open Algebraic TauCeti

structure Line (s : Param) (ι : Type) where
  U : ι → Set (Surface s)
  op : ∀ i, IsZariskiOpen (U i)
  cover : ∀ x, ∃ i, x ∈ U i
  g : ι → ι → Surface s → ℂ
  regular : ∀ i j, IsRegular (g i j) (U i ∩ U j)
  unit : ∀ i j x, x ∈ U i → x ∈ U j → g i j x ≠ 0
  cocycle : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → g i j x * g j k x = g i k x

namespace Line

variable {ι : Type} (L : Line s ι) {i k l : ι} (h : Good s)

include h in
theorem isOpen (i : ι) : IsOpen (L.U i) := (L.op i).open_set h

def ratio (i j : ι) (p : Surface s) := Real.log (‖L.g i j p‖^2)

theorem ratio_add (hi : p ∈ L.U i) (hk : p ∈ L.U k) (hl : p ∈ L.U l) :
    L.ratio i k p + L.ratio k l p = L.ratio i l p := by
  rw [ratio,ratio,ratio,← L.cocycle _ _ _ p hi hk hl,norm_mul,mul_pow,Real.log_mul]
  · exact pow_ne_zero _ (norm_ne_zero_iff.mpr (L.unit _ _ _ hi hk))
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr (L.unit _ _ _ hk hl))

include h in
theorem ratio_cd (z : Probe s) (hi : z.j z.x ∈ L.U i) (hk : z.j z.x ∈ L.U k) :
    ContDiffAt ℝ 2 (L.ratio i k ∘ z.j) z.x ∧ lap (L.ratio i k ∘ z.j) z.x z.v = 0 := by
  have ha := (L.regular i k).hol ((L.isOpen h i).inter (L.isOpen h k))
    (z.hj.analytic _ z.hx) ⟨hi,hk⟩
  have hn := L.unit _ _ _ hi hk
  refine ⟨((ha.contDiffAt.restrict_scalars ℝ).norm_sq ℝ).log
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hn)),?_⟩
  have he : leviForm (L.ratio i k ∘ z.j) z.x = 0 :=
    leviForm_log_norm_sq_eq_zero ha.contDiffAt hn
  rw [lap,he]
  rfl

/-- Local weights, with the convention that the metric is exp(-φ). -/
structure Hermitian where
  φ : ι → Surface s → ℝ
  cd : ∀ i (z : Probe s), z.j z.x ∈ L.U i → ContDiffAt ℝ 2 (φ i ∘ z.j) z.x
  change : ∀ i j x, x ∈ L.U i → x ∈ L.U j → φ i x - φ j x = L.ratio i j x

end Line

end K3HermanRings.Picard
end
