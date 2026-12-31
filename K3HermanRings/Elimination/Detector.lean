module

public import K3HermanRings.Elimination.Models
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic

/-! # One real polynomial for the common smooth locus -/

@[expose] public noncomputable section

namespace K3HermanRings.Elimination

open Penteract MvPolynomial Set
open scoped Topology Real



/-- Finite generation and a sum of squares reduce all the local
determinants to one polynomial on the space of real parameters. -/
theorem exact_detector :
    ∃ Δ : Detector, Δ ≠ 0 ∧ ∀ s : Param, eval s Δ ≠ 0 ↔ Good s := by
  classical
  let S := {p : Detector | ∀ t : Param, eval t p ≠ 0 → Good t}
  have hg : (Ideal.span S).FG := IsNoetherian.noetherian _
  obtain ⟨T,hT,hS⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp hg
  change Ideal.span S = Ideal.span (T : Set Detector) at hS
  let Δ := ∑ p ∈ T, p^2
  have he (s : Param) : eval s Δ ≠ 0 ↔ Good s := by
    rw [← not_iff_not,not_not]
    simp only [Δ,map_sum,map_pow,Finset.sum_eq_zero_iff_of_nonneg
      (fun p _ => sq_nonneg (eval s p)),sq_eq_zero_iff]
    constructor
    · intro hz hs
      obtain ⟨p,hp,hp'⟩ := neighborhood hs
      have h : p ∈ Ideal.span S := Ideal.subset_span (show p ∈ S from hp')
      have hk : Ideal.span S ≤ RingHom.ker (eval s) := by
        rw [hS]
        exact Ideal.span_le.mpr (fun q hq => RingHom.mem_ker.mpr (hz q hq))
      exact hp (RingHom.mem_ker.mp (hk h))
    · exact fun h p hp => by_contra fun hn => h (hT hp s hn)
  obtain ⟨s,hs⟩ := exists_good
  exact ⟨Δ,fun h => (he s).mpr hs (by rw [h,map_zero]),he⟩

end K3HermanRings.Elimination
end
