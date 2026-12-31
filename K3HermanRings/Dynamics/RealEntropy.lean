module

public import K3HermanRings.Dynamics.Rotation
public import Mathlib.Dynamics.TopologicalEntropy.Semiconj
import Mathlib.Tactic

/-!
# Topological entropy on compact subsets of the Fatou set

For every entourage, a single finite cover shadows orbit segments of
every length. We use Mathlib's topological entropy and restriction theorem.
-/

public noncomputable section

namespace K3HermanRings

open Set Filter Dynamics ExpGrowth
open scoped Topology ENNReal

variable {X : Type*} [MetricSpace X] {K : Set X} {T : X ≃ₜ X}

theorem iterate_nat (T : X ≃ₜ X) (n : ℕ) (x : X) :
    (T ^ (n:ℤ)) x = T^[n] x := by
  rw [zpow_natCast]
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',Homeomorph.mul_apply,ih,Function.iterate_succ_apply']

theorem one_cover (hk : IsCompact K) (h : K ⊆ fatou T) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset X, ∀ n : ℕ,
      IsDynCoverOf T K {p | dist p.1 p.2 < ε} n S := by
  let U (x : X) := {y : X | ∀ i : ℤ, dist ((T ^ i) x) ((T ^ i) y) < ε}
  have hn : ∀ x ∈ K, U x ∈ 𝓝 x := by
    intro x hx
    have hc : EquicontinuousAt (fun n : ℤ => ⇑(T ^ n)) x := interior_subset (h hx)
    exact Metric.equicontinuousAt_iff_right.mp hc ε he
  obtain ⟨S,_,hs⟩ := hk.elim_nhds_subcover U hn
  refine ⟨S,fun n x hx => ?_⟩
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hs hx)
  refine ⟨y,hy,mem_dynEntourage.mpr fun k _ => ?_⟩
  change dist (T^[k] x) (T^[k] y) < ε
  rw [dist_comm,← iterate_nat,← iterate_nat]
  exact hxy k

theorem compact_entropy_zero (hk : IsCompact K) (hn : K.Nonempty) (h : K ⊆ fatou T) :
    coverEntropy T K = 0 := by
  refine le_antisymm ?_ (coverEntropy_nonneg T hn)
  rw [coverEntropy_eq_iSup_basis Metric.uniformity_basis_dist]
  refine iSup₂_le fun ε he => ?_
  obtain ⟨S,hS⟩ := one_cover hk h he
  rw [coverEntropyEntourage]
  refine (expGrowthSup_monotone (b := fun _ => ((S.card:ℕ∞) + 1).toENNReal) ?_).trans_eq
    (expGrowthSup_const ?_ ?_)
  · exact fun n => ENat.toENNReal_mono ((hS n).coverMincard_le_card.trans (by simp))
  · simp
  · simp

theorem restricted_entropy_zero (hk : IsCompact K) (hn : K.Nonempty)
    (h : K ⊆ fatou T) (hinv : MapsTo T K K) :
    coverEntropy (hinv.restrict T K K) univ = 0 := by
  rw [coverEntropy_restrict hinv,compact_entropy_zero hk hn h]

end K3HermanRings
end
