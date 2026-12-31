module

public import K3HermanRings.Numerals
public import K3HermanRings.Paper.System
public import K3HermanRings.Smoothing.Persistence
public import K3HermanRings.Central.Pole
import Mathlib.Tactic

/-! # Real dynamics of the singular fibers and the persistence interval -/

@[expose] public noncomputable section

open scoped K3HermanRings.Numerals

namespace K3HermanRings.Paper

open Projective Penteract Set Filter MeasureTheory
open scoped Topology Real ENNReal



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

section Proofs

open Smoothing Model

theorem singular_dynamics {t : Phase} (ht : ∀ i, t i ≠ 0) : SingularDynamics t := by
  exact ⟨⟨_,Central.singular t⟩,Central.atX ht,Central.first ht,Central.second ht,
    Central.squares (Central.atY ht),Central.squares (Central.atX ht),
    fun p => ⟨Central.free (Central.atY ht) p,Central.free (Central.atX ht) p,Central.first_y ht p,Central.second_x ht p⟩,
    Central.rotation ht⟩

theorem persistence (v : Param) {t : Phase} (ht : ∀ i, t i ≠ 0) : Persists v t := by
  obtain ⟨S,rfl,_,δ,hδ,hw⟩ := Smoothing.persistence v ht
  refine ⟨Central.base,left S,right S,iterateLift S false,iterateLift S true,Central.angular_tor,
    δ,hδ,?_⟩
  intro w h l hl
  obtain ⟨h₀,_,hs⟩ := hw w h
  obtain ⟨hr,hg,hi⟩ := hs l hl
  refine ⟨hr,g hg,?_,different hg,?_,fun b x =>
    ⟨analytic_left hg b x,analytic_right hg b x,left_tor hg b x,right_tor hg b x⟩,
    hi,fun x => ⟨analytic_iterate hg false x,analytic_iterate hg true x,
    iterate_tor hg x,inverse_tor hg x⟩⟩
  · intro x y
    have he : Model.smooth S.v (param (l,w)) = central w + l • S.v := fiber_eq S (l,w)
    rw [← he]
    exact graph hg x y
  · rintro rfl
    exact zero_graph hg h₀

end Proofs
end K3HermanRings.Paper
end
