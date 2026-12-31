module

public import K3HermanRings.Green.Current
public import K3HermanRings.Orbit.Line
public import K3HermanRings.Dynamics.Rotation
public import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic

/-! # Local uniform bounds for all iterates on the two-sided Fatou set -/

@[expose] public noncomputable section

namespace K3HermanRings.Green

open Projective Geometry Model Penteract Deck Intersection Pencil Set Filter Calculus MeasureTheory
  K3HermanRings.Lattice Residue Volume Picard
open scoped Topology Real ContDiff

variable {s : Param}

open Metric

variable (h : Good s) {U K : Set CPhase} {j : CPhase → Surface s} {x : CPhase}

theorem local_slope (P : Pencil s) (hj : Chart U j) (hx : x ∈ U)
    (hp : j x ∈ fatou (T h)) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∀ (n : ℤ) (v : CPhase),
      (shift h n P).normSq j y v ≤ C * ‖v‖^2 := by
  obtain ⟨δ,hδ,ht⟩ := Orbit.to_affine (show (0:ℝ)<1 from zero_lt_one)
  obtain ⟨ε,hε,he⟩ := uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous (P.cont h)) δ hδ
  have heq : EquicontinuousAt (fun n : ℤ => ⇑(T h ^ n)) (j x) := interior_subset hp
  obtain ⟨R,hR,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (hj.domain.mem_nhds hx)
    ((hj.analytic _ hx).cont.preimage_mem_nhds
      (Metric.equicontinuousAt_iff_right.mp heq ε hε)))
  let r := R/2
  have hr : 0 < r := half_pos hR
  refine ⟨(2 / r)^2,?_⟩
  filter_upwards [ball_mem_nhds x hr] with y hy n v
  let Q := shift h n P
  obtain ⟨i,hi⟩ := Orbit.pick (Q (j x))
  have hq (z) (hz : z ∈ ball x R) : (Q (j z)).rep i ≠ 0 ∧
      ‖Q.localFun j i z - Q.localFun j i x‖ < 1 :=
    ht i _ _ hi (he (by rw [dist_comm]; exact (hb hz).2 n))
  have hy' : y ∈ ball x R := ball_subset_ball (half_le_self hR.le) hy
  have hs : ball y r ⊆ ball x R := ball_subset_ball' (by
    change R/2 + dist y x ≤ R
    linarith [show dist y x < R/2 from hy])
  have hd : DifferentiableOn ℂ (Q.localFun j i) (ball y r) :=
    fun z hz => (Q.hol (hj.analytic z (hb (hs hz)).1) (hq z (hs hz)).1).differentiableAt.differentiableWithinAt
  have hm : MapsTo (Q.localFun j i) (ball y r) (closedBall (Q.localFun j i y) 2) := by
    intro z hz
    rw [mem_closedBall]
    refine (dist_triangle_right _ _ (Q.localFun j i x)).trans ?_
    rw [dist_eq_norm,dist_eq_norm]
    linarith [(hq z (hs hz)).2,(hq y hy').2]
  have hd' := Complex.norm_fderiv_le_div_of_mapsTo_ball hd hm hr
  rw [Q.norm_eq (hj.analytic _ (hb hy').1) (hq y hy').1,← mul_pow]
  exact (mul_le_of_le_one_left (sq_nonneg _) (density_le _)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (((fderiv ℂ (Q.localFun j i) y).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hd' (norm_nonneg _))) _)

theorem compact_slope (P : Pencil s) (hj : Chart U j) (hk : IsCompact K)
    (hs : K ⊆ U) (hp : MapsTo j K (fatou (T h))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ (n : ℤ) (v : CPhase),
      (shift h n P).normSq j y v ≤ C * ‖v‖^2 := by
  let ok (C : ℝ) y := ∀ (n : ℤ) (v : CPhase), (shift h n P).normSq j y v ≤ C * ‖v‖^2
  have mono {C D : ℝ} {y} (hcd : C ≤ D) (hc : ok C y) : ok D y :=
    fun n v => (hc n v).trans (mul_le_mul_of_nonneg_right hcd (sq_nonneg _))
  refine hk.induction_on (p := fun V => ∃ C, 0 ≤ C ∧ ∀ y ∈ V, ok C y) ?_ ?_ ?_ ?_
  · exact ⟨0,le_rfl,by simp⟩
  · rintro V W hv ⟨C,hc,he⟩
    exact ⟨C,hc,fun y hy => he y (hv hy)⟩
  · rintro V W ⟨C,hc,he⟩ ⟨D,_,he'⟩
    exact ⟨max C D,hc.trans (le_max_left _ _),fun y hy => hy.elim
      (fun h => mono (le_max_left _ _) (he y h))
      (fun h => mono (le_max_right _ _) (he' y h))⟩
  intro y hy
  obtain ⟨C,hc⟩ := local_slope h P hj (hs hy) (hp hy)
  exact ⟨{y | ok C y},mem_nhdsWithin_of_mem_nhds hc,
    max C 0,le_max_right _ _,fun _ hv => mono (le_max_left _ _) hv⟩

end K3HermanRings.Green
end
