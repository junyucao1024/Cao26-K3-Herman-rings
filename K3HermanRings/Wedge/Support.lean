module

public import K3HermanRings.Wedge.Decay
import Mathlib.Tactic

/-! # Support of the Green product by local estimates alone -/

@[expose] public noncomputable section

namespace K3HermanRings.Wedge

open Projective Geometry Model Penteract Deck Intersection Pencil Set Filter MeasureTheory
  K3HermanRings.Lattice Volume Green K3HermanRings.Maximal
open scoped Topology Real ContDiff

variable {s : Param}

variable (h : Good s) {U K : Set CPhase} {j : CPhase → Surface s}
  {ν : ProbabilityMeasure (Surface s)}

theorem compact_zero (A : C(Surface s,ℝ))
    (hj : Chart U j) (hk : IsCompact K) (hs : K ⊆ U) (hp : MapsTo j K (fatou (T h)))
    (ha : ∀ p ∉ j '' K, A p = 0) :
    Tendsto (fun b : ℕ × ℕ => pair h true b.1 b.2 A) atTop (𝓝 0) := by
  obtain ⟨C,hc,he⟩ := uniform_bound h hj hk hs hp
  have ht := (((tendsto_pow_atTop_nhds_zero_of_lt_one q_pos.le q_lt).comp
    fst_top).mul_const C).const_mul ‖A‖
  have hu := ht.mul_const (24 * π^2)
  simp only [zero_mul,mul_zero,Function.comp_apply] at hu
  refine squeeze_zero_norm (fun b => ?_) hu
  rw [Real.norm_eq_abs]
  have hq := q_pos
  refine estimate h true 0 b.2 (by positivity)
    (show Continuous (fun p => A p * density h true b.1 b.2 p) from
      A.continuous.mul (continuous _ _ _ _)) ?_
  intro p
  have hn := nonnegative h true 0 b.2 p
  by_cases hz : p ∈ j '' K
  · obtain ⟨x,hx,rfl⟩ := hz
    rw [abs_mul,abs_of_nonneg (nonnegative _ _ _ _ _),mul_assoc ‖A‖]
    exact mul_le_mul (A.norm_coe_le_norm _) (he _ hx _ _) (nonnegative _ _ _ _ _) (norm_nonneg _)
  rw [ha p hz,zero_mul,abs_zero]
  positivity

theorem Product.away (hv : Product h ν) :
    Disjoint (ν : Measure (Surface s)).support (fatou (T h)) := by
  rw [Set.disjoint_left]
  intro p hu hp
  obtain ⟨U,j,x,hx,hj,rfl⟩ := atlas h p
  have hw : j ⁻¹' fatou (T h) ∈ 𝓝 x :=
    (hj.analytic _ hx).cont.preimage_mem_nhds (isOpen_interior.mem_nhds hp)
  obtain ⟨K,L,χ,hk,hs,hn,hχ,h₁,h₀⟩ := cutoff hj hx hw
  let A : C(Surface s,ℝ) := ⟨fun p => |χ p|,(hχ.cont h).abs⟩
  have ht := compact_zero h A hj hk (hs.trans inter_subset_left)
    (fun _ hx => (hs hx).2) (fun p hp => by simp [A,h₀ p hp])
  have hz := tendsto_nhds_unique (hv A) (ht.div_const (12*π^2))
  rw [zero_div] at hz
  refine (ne_of_gt ?_) hz
  apply (integral_pos_iff_support_of_nonneg (fun _ => abs_nonneg _)
    (A.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).2
  apply (Measure.mem_support_iff_forall _).1 hu
  exact mem_of_superset hn fun p hp => by simp [Function.mem_support,h₁ p hp]

end K3HermanRings.Wedge
end
