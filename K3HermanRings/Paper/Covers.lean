module

public import K3HermanRings.Cover.Principal
import Mathlib.Tactic

/-! # Universal equations on local double-cover charts -/

@[expose] public noncomputable section

namespace K3HermanRings.Paper

open Projective Penteract Set Filter MeasureTheory
open scoped Topology Real ENNReal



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

section Proofs

open Cover Block

theorem linear_other {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {M : Block R} (h : M.Patch) (x : S) :
    (M.change (algebraMap R S)).other x =
      (-(wedge M.a M.d) * Ring.inverse M.pivot) • (1:S) +
      (-M.leading * Ring.inverse M.pivot) • x := by
  simp only [Block.other,change_leading,change_pivot,inverse_map _ h.second,Algebra.smul_def,
    map_mul,map_neg]
  have hw : wedge (M.change (algebraMap R S)).a (M.change (algebraMap R S)).d =
      algebraMap R S (wedge M.a M.d) := by simp [change,wedge]
  rw [hw]
  ring

theorem presented (s : Param) (D : OpenData) : Presented s D.e D.i D.j (D.den s) := by
  let M := D.table s
  obtain ⟨h₁,h₂,h₃,h₄⟩ := D.finite_free s
  refine ⟨M.a₀,M.a₁,-(wedge M.a M.d)*Ring.inverse M.pivot,-M.leading*Ring.inverse M.pivot,
    h₁,h₂,h₃,h₄,?_⟩
  intro S _ _ _ _ r t u v hr hu
  have he := (D.equations s S r t u v).symm
  rw [show basePoint (D.den s) = D.coords s from rfl,he,(D.patch s).dehom_iff S hr hu,linear_other (D.patch s)]
  rfl

theorem double_cover (s : Param) (h : Good s) (σ : Equiv.Perm Slot) (p : PPair) :
    ∃ (e : Digit → Digit) (y : Vec) (i j : Fin 3) (d : MvPolynomial Digit ℝ),
      proj (Cover.fixed e y) = p ∧ MvPolynomial.aeval y d ≠ 0 ∧ Presented (relabel s σ) e i j d := by
  obtain ⟨D,y,hp,hd⟩ := open_cover h σ p
  exact ⟨_,y,_,_,_,hp,hd,presented _ D⟩

end Proofs
end K3HermanRings.Paper
end
