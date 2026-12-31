module

public import K3HermanRings.Picard.Curvature
import Mathlib.Tactic

/-! # The algebraic Chern subspace and its rank -/

@[expose] public noncomputable section

namespace K3HermanRings.Picard

open Projective Geometry Cover Model Penteract Deck Intersection Pencil Set Filter Calculus MeasureTheory
  K3HermanRings.Lattice Residue Volume
open scoped Topology Real ContDiff

variable {s : Param} {p : Surface s}

open TauCeti

namespace Line

variable {ι κ : Type} {L : Line s ι} {M : Line s κ} (E : Iso L M)
  (H : L.Hermitian) (K : M.Hermitian)

def difference (E : Iso L M) (H : L.Hermitian) (K : M.Hermitian) (p : Surface s) :=
  H.φ (L.pick p) p - K.φ (M.pick p) p - E.logNorm (L.pick p) (M.pick p) p

theorem value {i j} (hi : p ∈ L.U i) (hj : p ∈ M.U j) :
    difference E H K p = H.φ i p - K.φ j p - E.logNorm i j p := by
  unfold difference
  linear_combination H.change _ _ p (L.mem p) hi - K.change _ _ p (M.mem p) hj -
    E.logNorm_eq (L.mem p) (M.mem p) hi hj

variable (h : Good s)

include h E in
theorem same : cl s H.curvature = cl s K.curvature := by
  have aux (z : Probe s) :
      ContDiffAt ℝ 2 (difference E H K ∘ z.j) z.x ∧
      (H.curvature - K.curvature) z = lap (difference E H K ∘ z.j) z.x z.v := by
    let i := L.pick (z.j z.x)
    let j := M.pick (z.j z.x)
    have hi : z.j z.x ∈ L.U i := L.mem _
    have hj : z.j z.x ∈ M.U j := M.mem _
    have hc : ContDiffAt ℝ 2 ((H.φ i ∘ z.j) - (K.φ j ∘ z.j)) z.x :=
      (H.cd i z hi).sub (K.cd j z hj)
    obtain ⟨hd,ht⟩ := E.logNorm_cd h z hi hj
    have he : difference E H K ∘ z.j =ᶠ[𝓝 z.x]
        ((H.φ i ∘ z.j) - (K.φ j ∘ z.j)) - (E.logNorm i j ∘ z.j) := by
      filter_upwards [(z.hj.analytic _ z.hx).cont.eventually
        (((L.isOpen h i).inter (M.isOpen h j)).eventually_mem ⟨hi,hj⟩)] with y hy
      exact value E H K hy.1 hy.2
    refine ⟨(hc.sub hd).congr_of_eventuallyEq he,?_⟩
    have hh : lap (difference E H K ∘ z.j) z.x z.v =
        lap (((H.φ i ∘ z.j) - (K.φ j ∘ z.j)) - (E.logNorm i j ∘ z.j)) z.x z.v := by
      rw [lap,lap,leviForm_congr_of_eventuallyEq he]
    rw [hh,lap_sub hc hd,ht,sub_zero,lap_sub (H.cd i z hi) (K.cd j z hj)]
    rfl
  exact cl_eq ⟨difference E H K,
    fun U j hj x hx => (aux ⟨U,j,x,0,hj,hx⟩).1,fun z => (aux z).2⟩

def classOf (h : Good s) (L : Line s ι) := cl s (L.exists_metric h).some.curvature

theorem compute (H : L.Hermitian) : classOf h L = cl s H.curvature :=
  same (Iso.refl L) _ H h

theorem Iso.class_eq (E : Iso L M) : classOf h L = classOf h M :=
  same E _ _ h

end Line

/-- The real span of first Chern classes of all algebraic line bundles,
using the Bott–Chern realization on complex points. -/
def néronSeveri (h : Good s) : Submodule ℝ (Class s) :=
  Submodule.span ℝ {a | ∃ (ι : Type) (L : Line s ι), Line.classOf h L = a}

def ρ (h : Good s) := Module.rank ℝ (néronSeveri h)

end K3HermanRings.Picard
end
