module

public import K3HermanRings.Double.Regular
import Mathlib.Tactic

/-! # The common open torus in the base and its inverse image -/

@[expose] public noncomputable section

namespace K3HermanRings.Double

open Projective Geometry Cover Model Penteract Deck Intersection Set Filter Cech MvPolynomial
open scoped Topology

variable {s : Param} {p : Surface s} {e b : Indices}

def core (s : Param) := {p : Surface s | ∀ e, p ∈ U s e}

theorem core_open (s : Param) : IsOpen (core s) := by
  rw [core,ofPred_forall]
  exact isOpen_iInter_of_finite (U_open s)

theorem open_projection (h : Good s) :
    IsOpenMap (fun p : Surface s => p.val.2) := by
  let f := fun p : Surface s => p.val.2
  have hc : Continuous f := continuous_subtypeVal.snd
  have hq := hc.isClosedMap.isQuotientMap hc (projection_surjective s)
  intro V hv
  have he : f ⁻¹' (f '' V) = V ∪ (A h) ⁻¹' V := by
    ext p
    change (∃ q ∈ V, q.val.2 = p.val.2) ↔ p ∈ V ∨ A h p ∈ V
    constructor
    · rintro ⟨q,hq,he⟩
      by_cases ht : p = q
      · exact Or.inl (ht.symm ▸ hq)
      exact Or.inr (by rwa [A_flips h he.symm ht])
    · exact fun hp => hp.elim (fun hu => ⟨p,hu,rfl⟩) (fun hu => ⟨A h p,hu,A_fixes h p⟩)
  change IsOpen (f '' V)
  rw [← hq.isCoinducing.isOpen_preimage,he]
  exact hv.union (hv.preimage (A h).continuous)

theorem line_density : Dense {p : PLine | ∀ i, p.rep i ≠ 0} := by
  have hd : Dense (univ.pi (fun _ : Digit => ({0} : Set ℂ)ᶜ)) :=
    dense_pi _ fun _ _ => dense_compl_singleton _
  intro p
  rw [mem_closure_iff_frequently,← show map point (𝓝 p.rep) = 𝓝 p from by
    rw [point_nhds p.rep_ne_zero,point_rep],frequently_map]
  apply (mem_closure_iff_frequently.mp (hd p.rep)).mono
  intro v hv i
  have hn : v i ≠ 0 := hv i trivial
  exact (digit_iff (rep_ne hn) rfl).mpr hn

theorem core_dense (h : Good s) : Dense (core s) := by
  have hd := dense_pi (s := fun _ : Digit => {p : PLine | ∀ i, p.rep i ≠ 0})
    univ (fun _ _ => line_density)
  intro p
  apply closure_mono _ ((hd.preimage (open_projection h)) p)
  intro q hp e i
  exact (show q.val.2 ∈ univ.pi (fun _ : Digit => {p : PLine | ∀ i, p.rep i ≠ 0}) from hp) i trivial (e i)

theorem Y_ne (hp : p ∈ core s) (e : Indices) (i : Digit) : Y e p i ≠ 0 :=
  div_ne_zero (hp (fun _ => e i + 1) i) (hp e i)

theorem core_of_Y (hp : p ∈ U s e) (hy : ∀ i, Y e p i ≠ 0) : p ∈ core s := by
  intro b
  rw [overlap hp]
  intro i
  unfold denom
  split
  · exact one_ne_zero
  · exact hy i

theorem W_ne (h : Good s) (hp : p ∈ U s e) : W e p ≠ 0 ↔ A h p ≠ p := by
  unfold Ne
  rw [not_iff_not,← sq_eq_zero_iff,relation hp]
  exact (deck_fixed h (fixed_valid _ _) (read_base hp)).symm

end K3HermanRings.Double
end
