module

public import K3HermanRings.Orbit.Bowen
import Mathlib.Tactic

/-! # Packing orbit segments by disjoint subsets of their graphs -/

public noncomputable section

namespace K3HermanRings.Orbit

open Filter Dynamics MeasureTheory Projective Penteract K3HermanRings.Lattice Deck
open scoped Real ENNReal

variable {s : Param} (h : Good s) {ε : ℝ}

theorem net_bound (he : 0 < ε) :
    ∃ C > (0:ℝ), ∀ n : ℕ, 0 < n → ∀ S : Finset (Surface s),
      IsDynNetIn (T h) Set.univ (relation (Surface s) ε) n S →
        (S.card : ℝ) ≤ C * (n:ℝ)^4 * growth^n := by
  obtain ⟨δ,hd,hh⟩ := uniform_mass h he
  refine ⟨4^4 * 24 * π^2 / δ,by positivity,?_⟩
  intro n hn S hS
  let P := graphPencils h n
  let μ := Volume.area h
  let B := bowen (T h) ε n
  have hi : Integrable (content h P) μ :=
    (content_cont h P).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdj : Set.PairwiseDisjoint (S : Set (Surface s)) B := by
    have hb : B = fun p => (dynEntourage (T h) (relation _ ε) n).inv.ball p :=
      funext (bowen_eq _ _ _)
    rw [hb]
    exact hS.2
  have hu : (S.card:ℝ) * δ ≤ (4*(n:ℝ))^2 *
      ((4*(n:ℝ))^2 * (24*π^2 * growth^n)) := by
    calc
      _ = ∑ _ ∈ S, δ := by simp
      _ ≤ ∑ p ∈ S, (4*(n:ℝ))^2 * ∫ q in B p, content h P q ∂μ :=
        Finset.sum_le_sum fun p _ => hh n hn p
      _ = (4*(n:ℝ))^2 * ∫ q in ⋃ p ∈ S, B p, content h P q ∂μ := by
        rw [← Finset.mul_sum,integral_biUnion_finset S
          (fun p _ => (bowen_open (T h).continuous ε n p).measurableSet)
          hdj (fun _ _ => hi.integrableOn)]
      _ ≤ (4*(n:ℝ))^2 * ∫ q, content h P q ∂μ := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact setIntegral_le_integral hi (Eventually.of_forall (content_nonneg h P))
      _ ≤ _ := mul_le_mul_of_nonneg_left (graph_mass h n) (sq_nonneg _)
  apply le_of_mul_le_mul_right _ hd
  exact hu.trans_eq (by field_simp)

theorem net_enat {X : Type} {f : X → X} {n : ℕ} {U : SetRel X X} {B : ℝ}
    (hb : ∀ S : Finset X, IsDynNetIn f Set.univ U n S → (S.card:ℝ) ≤ B) :
    (netMaxcard f Set.univ U n).toENNReal ≤ ENNReal.ofReal B := by
  obtain ⟨m,hm⟩ := exists_nat_gt B
  have hf : netMaxcard f Set.univ U n < ⊤ := by
    apply lt_of_le_of_lt _ (ENat.natCast_lt_top m)
    exact iSup₂_le fun S hs => by exact_mod_cast ((hb S hs).trans hm.le)
  obtain ⟨S,hs,he⟩ := (netMaxcard_finite_iff _ _ _ _).mp hf
  rw [← he,ENat.toENNReal_coe,← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (hb S hs)

end K3HermanRings.Orbit
end
