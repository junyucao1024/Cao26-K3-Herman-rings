module

public import K3HermanRings.Elimination.Incidence
public import K3HermanRings.Triple.Equivalence
import Mathlib.Tactic

/-! # The entire common smooth locus is a nonempty real Zariski open -/

@[expose] public noncomputable section

namespace K3HermanRings.Elimination

open Penteract MvPolynomial Set
open scoped Topology Real



theorem neighborhood {s : Param} (h : Good s) :
    ∃ p : Detector, eval s p ≠ 0 ∧ ∀ t, eval t p ≠ 0 → Good t := by
  classical
  obtain ⟨p,hp,he⟩ := eliminate jets ((critical _).mpr h.1)
  let I := {ij : Slot × Slot // ij.1 ≠ ij.2}
  have hd (u : I) : Excludes (double u.val.1 u.val.2) (baseChange s) :=
    (vanish _ _ _ u.property).mpr (fun hu => h.2 ⟨_,_,u.property,hu⟩)
  choose f hf hc using fun u => eliminate _ (hd u)
  refine ⟨p * ∏ u, f u,?_,?_⟩
  · rw [map_mul,map_prod]
    exact mul_ne_zero hp (Finset.prod_ne_zero_iff.mpr fun i _ => hf i)
  intro t ht
  rw [map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff] at ht
  refine ⟨(critical _).mp (he t ht.1),?_⟩
  rintro ⟨i,j,hij,hz⟩
  let u : I := ⟨(i,j),hij⟩
  exact (vanish _ _ _ hij).mp (hc u t (ht.2 u (Finset.mem_univ u))) hz

theorem smooth_locus :
    (∃ s, Triple.SmoothModels s) ∧
    ∀ s, Triple.SmoothModels s ↔
      ∃ p : Detector, eval s p ≠ 0 ∧ ∀ t, eval t p ≠ 0 → Triple.SmoothModels t := by
  simp only [← Triple.good_iff]
  exact ⟨exists_good,fun _ => ⟨neighborhood,fun ⟨_,hs,ht⟩ => ht _ hs⟩⟩

end K3HermanRings.Elimination
end
