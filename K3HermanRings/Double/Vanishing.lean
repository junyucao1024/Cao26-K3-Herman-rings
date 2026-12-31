module

public import K3HermanRings.Double.Obstructions
public import K3HermanRings.Double.Overlap
public import K3HermanRings.Double.Reduction
import Mathlib.Tactic

/-! # Vanishing of algebraic Čech H¹ of the structure sheaf -/

@[expose] public noncomputable section

namespace K3HermanRings.Double

open Projective Geometry Cover Model Penteract Deck Intersection Set Filter Cech MvPolynomial
open scoped Topology

variable {s : Param} {p : Surface s} {e b : Indices}

theorem correct (v : Indices → Coeff) (hs : ∀ e b, supported e b (v b - v e)) :
    ∃ c : Coeff, ∀ e, supported e e (v e - c) := by
  classical
  have common (k : Key) : ∃ a, ∀ e, ¬ allowed e e k → v e k = v a k := by
    by_cases he : ∃ a, ¬ allowed a a k
    · obtain ⟨a,ha⟩ := he
      exact ⟨a,fun _ h => obstruction hs h ha⟩
    exact ⟨0,fun e h => (he ⟨e,h⟩).elim⟩
  choose a ha using common
  let L := Finset.univ.biUnion fun e => (v e).support
  let c : Coeff := Finsupp.onFinset L (fun k => v (a k) k)
    (fun k hk => Finset.mem_biUnion.mpr ⟨a k,Finset.mem_univ _,Finsupp.mem_support_iff.mpr hk⟩)
  refine ⟨c,fun e k hk => ?_⟩
  by_contra hn
  exact hk (by rw [sub_apply,ha k e hn]; exact sub_self _)

theorem four (h : Good s) : Splits h (U s) := by
  intro f hr he
  choose c hc hc' using fun e b => overlap_series h (hr e b)
  let v := c 0
  have hv (e b : Indices) : v b - v e = c e b := by
    apply expansion_unique h
    intro p hp
    unfold v
    rw [map_sub,Pi.sub_apply,hc' 0 b hp,hc' 0 e hp,hc' e b hp,
      ← he 0 e b p (hp 0) (hp e) (hp b),add_sub_cancel_left]
  obtain ⟨r,hcon⟩ := correct v fun e b => by rw [hv]; exact hc e b
  let z := fun a => realizeSum (s := s) a (v a - r)
  have hz (a : Indices) : Regular h (z a) (U s a) := reg_sum h (hcon a)
  refine ⟨z,hz,?_⟩
  intro e b x hx hx'
  have ht : Regular h (fun y => z b y - z e y) (U s e ∩ U s b) :=
    ((hz b).mono inter_subset_right).sub ((hz e).mono inter_subset_left)
  refine eq_core (hr e b) ht ((U_open _ _).inter (U_open _ _)) ?_ (x := x) ⟨hx,hx'⟩
  intro p hp
  change f e b p = z b p - z e p
  unfold z
  rw [sum_value hp,sum_value hp,← Pi.sub_apply,← map_sub,
    sub_sub_sub_cancel_right,hv,hc' e b hp]

/-- No restriction on the cover, on its index type, or on the denominators. -/
theorem h1_zero (h : Good s) {ι : Type*} (V : ι → Set (Surface s))
    (ho : ∀ i, ZOpen h (V i)) (hc : ∀ x, ∃ i, x ∈ V i) : Splits h V :=
  reduction h (four h) V ho hc

end K3HermanRings.Double
end
