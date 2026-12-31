module

public import K3HermanRings.Cover.Branch
public import K3HermanRings.Geometry.Atlas
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic

/-!
# Connectedness from a ramified double cover

The projection is a quotient map. Saturating a clopen set amounts to
adding its translate under the involution. A single ramified fiber
then forces the whole surface to lie on the same side.
-/

public noncomputable section

namespace K3HermanRings.Geometry

open Projective Penteract Cover Deck Set

instance lineConnected : ConnectedSpace PLine := by
  have hr : 1 < Module.finrank ℝ Vec := by
    rw [Module.finrank_pi_fintype]
    norm_num [Complex.finrank_real_complex,Fin.sum_univ_two]
  have hn : ConnectedSpace Nonzero := isConnected_iff_connectedSpace.mp
    (isConnected_compl_singleton_of_one_lt_rank (Module.one_lt_rank_of_one_lt_finrank hr) 0)
  exact quotient_line.surjective.connectedSpace quotient_line.continuous

variable {s : Param}

theorem clopen_image (h : Good s) {U : Set (Surface s)} (hU : IsClopen U) :
    IsClopen ((fun p : Surface s => p.val.2) '' U) := by
  let f (p : Surface s) := p.val.2
  have hc : Continuous f := continuous_subtypeVal.snd
  have hq := hc.isClosedMap.isQuotientMap hc (projection_surjective s)
  have he : f ⁻¹' (f '' U) = U ∪ (A h) ⁻¹' U := by
    ext p
    change (∃ q ∈ U, q.val.2 = p.val.2) ↔ p ∈ U ∨ A h p ∈ U
    constructor
    · rintro ⟨q,hq,he⟩
      have hh : q ∈ ({p,A h p} : Set _) := by rw [← A_fiber h p]; exact he
      rcases (mem_insert_iff.mp hh) with rfl|h'
      · exact Or.inl hq
      · exact Or.inr ((mem_singleton_iff.mp h') ▸ hq)
    · exact fun hp => hp.elim (fun hu => ⟨p,hu,rfl⟩) (fun hu => ⟨A h p,hu,A_fixes h p⟩)
  change IsClopen (f '' U)
  rw [← hq.isClopen_preimage,he]
  exact hU.union (hU.preimage (A h).continuous)

theorem clopen_fixed (h : Good s) {p : Surface s} (hp : A h p = p)
    {U : Set (Surface s)} (hU : IsClopen U) (hn : U.Nonempty) : p ∈ U := by
  have hall := (clopen_image h hU).eq_univ (hn.image _)
  have hp' : p.val.2 ∈ (fun q : Surface s => q.val.2) '' U := by rw [hall]; trivial
  obtain ⟨q,hq,he⟩ := hp'
  have hh : q ∈ ({p,A h p} : Set _) := by rw [← A_fiber h p]; exact he
  have : q = p := by simpa [hp] using hh
  exact this ▸ hq

theorem connected (h : Good s) : ConnectedSpace (Surface s) := by
  obtain ⟨p,hp⟩ := exists_fixed h
  refine { toPreconnectedSpace := preconnectedSpace_iff_clopen.mpr ?_, toNonempty := ⟨p⟩ }
  intro U hU
  by_cases hn : U.Nonempty
  · right
    refine eq_univ_of_forall fun q => by
      by_contra hq
      exact clopen_fixed h hp hU.compl ⟨q,hq⟩ (clopen_fixed h hp hU hn)
  · exact Or.inl (not_nonempty_iff_eq_empty.mp hn)

end K3HermanRings.Geometry
end
