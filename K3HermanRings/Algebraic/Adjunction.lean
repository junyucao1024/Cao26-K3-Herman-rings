module

public import K3HermanRings.Algebraic.Comparison
public import K3HermanRings.Algebraic.Determinant
import Mathlib.Tactic

/-! # Triviality of the algebraic canonical bundle in affine coordinates -/

@[expose] public noncomputable section

namespace K3HermanRings.Algebraic

open Projective Geometry Cover Model Penteract Deck Intersection Set Filter Cech MvPolynomial Double
open scoped Topology

variable {s : Param} {p : Surface s} {e b : Indices}

open Residue

/-- The frames of the sixteen ordinary affine charts. -/
def standardPair (d : Indices) : PairFrame :=
  ⟨fun i => basis (d i),fun i => basis (d i + 1),fun i => basis_pair (d i)⟩

theorem standard_lift (d : Indices) (x : Vec) : (standardPair d).lift x = fixed d x := by
  funext i j
  rw [fixed_eq,PairFrame.lift,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change basis (d i) j + x i * basis (d i + 1) j = _
  by_cases he : d i = j
  · simp [he]
  rw [show d i + 1 = j from (by decide : ∀ a b : Digit, a ≠ b → a+1=b) _ _ he]
  simp [he,Ne.symm he]

def standard (e d : Indices) : Frame := ⟨standardPair d,standardPair e⟩

theorem standard_param {d : Indices} (hp : p ∈ box s e d) :
    (standard e d).param (axis d p.val.1,Y e p) = p.val := by
  simp only [standard,Frame.param,Frame.lift,project,standard_lift,base_eq hp.2,← read_base hp.1]

theorem standard_sees {d : Indices} (hp : p ∈ box s e d) : (standard e d).sees p.val :=
  standard_param hp ▸ Frame.sees_param _ _

theorem standard_read {d : Indices} (hp : p ∈ box s e d) :
    vec ((standard e d).readOn p) = coords e d p := by
  rw [Frame.readOn,← standard_param hp,Frame.read_param]
  rfl

theorem standard_equations (s : Param) (e d : Indices) (z : Four) (i : Digit) :
    (standard e d).sectionAt s z i = aeval (vec z) (polyEq s e d i) := by
  rw [eval_poly,standard,Frame.sectionAt,standard_lift,standard_lift]
  rfl

/-- Full Jacobian rank in every standard affine chart. -/
theorem smooth (h : Good s) {d : Indices} (hp : p ∈ box s e d) :
    Function.Surjective ((standard e d).J s ((standard e d).readOn p)) :=
  Frame.full_rank _ h (Frame.zero _ (standard_sees hp))

/-- The adjunction formula on the principal open D(a). The numerator is
a nonzero constant. The two differentials are restrictions of linear
forms L on the ambient affine coordinates. -/
theorem adjunction (h : Good s) {d : Indices} (hp : p ∈ box s e d) :
    ∃ (L : Row) (a : Cech.Poly Axes),
      aeval (coords e d p) a ≠ 0 ∧
      (standard e d).wt ≠ 0 ∧
      (∀ z, aeval (vec z) a = (L.prod ((standard e d).J s z)).det) ∧
      ∀ (j : CPhase → Surface s) (u : CPhase), HolAt j u → j u ∈ box s e d →
        aeval (coords e d (j u)) a ≠ 0 → omega j u =
          (standard e d).wt / aeval (coords e d (j u)) a *
            (fderiv ℂ (L ∘ (standard e d).readOn ∘ j) u).det := by
  let F := standard e d
  obtain ⟨L,hL⟩ := supplement (smooth h hp)
  obtain ⟨a,ha⟩ := det_polynomial F s L
  refine ⟨L,a,?_,F.wt_ne,ha,?_⟩
  · rw [← standard_read hp,ha]
    exact (Residue.regular_iff _).mp hL
  intro j u hj hu hn
  rw [fderiv_comp u L.differentiableAt
    (F.read_analytic hj (standard_sees hu)).differentiableAt,L.fderiv,
    div_mul_eq_mul_div,eq_div_iff hn,← standard_read hu,ha]
  exact Residue.formula h hj (standard_sees hu) L

end K3HermanRings.Algebraic
end
