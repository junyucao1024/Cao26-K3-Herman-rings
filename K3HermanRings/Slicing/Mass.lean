module

public import K3HermanRings.Slicing.Pencils
import Mathlib.Tactic

/-! # Mixed area on one chart inside a Bowen ball -/

@[expose] public noncomputable section

namespace K3HermanRings.Slicing

open Metric Set Calculus Reparam MeasureTheory Projective Intersection Pencil
  Penteract Deck K3HermanRings.Lattice Orbit
open scoped Real

variable {s : Param} {j : CPhase → Surface s} {U S : Set CPhase}
  {p : Surface s} {h : Good s} {L δ ε : ℝ} {k m n : ℕ}

def localCost (k : ℕ) (δ : ℝ) := 4 * δ^2 * π^2 * (allowance k * δ)^2

theorem localCost_pos (k : ℕ) (hδ : 0 < δ) : 0 < localCost k δ := by
  have := allowance_pos k
  unfold localCost
  positivity

theorem cross_bound {f : Scalar} {x : CPhase} (hd : ∀ i, ‖d f i x‖ ≤ δ) (g : Scalar) :
    cross f g x ≤ 2 * δ^2 * (‖d g 0 x‖^2 + ‖d g 1 x‖^2) := by
  have hh : ‖jac f g x‖ ≤ δ * (‖d g 1 x‖ + ‖d g 0 x‖) := by
    rw [jac_eq,mul_add]
    apply le_trans (norm_sub_le _ _)
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (hd 0) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hd 1) (norm_nonneg _))
  apply le_trans (mul_le_of_le_one_left (sq_nonneg ‖jac f g x‖)
    ((mul_le_of_le_one_left (density_pos (g x)).le (density_le (f x))).trans (density_le _)))
  apply (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
  rw [mul_pow,mul_assoc,mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖d g 1 x‖ - ‖d g 0 x‖)]) (sq_nonneg _)

theorem chart_mass (blk : Block (T h) L k m δ ε) (hj : Chart U j) (hu : bi 2 ⊆ U)
    (hi : ∀ y ∈ bi 2, near p (j y) δ) (hs : IsCompact S) (hb : S ⊆ bi 1)
    (ht : MapsTo j S (bowen (T h) ε (k*m*n+1) p)) (a b : Ax) :
    ∫ y in j '' S, Pencil.mixed h (H s a) (shift h (↑(k*m*n):ℤ) (H s b)) y ∂Volume.area h ≤
      localCost k δ * cost k m L ^ n := by
  let f := localCoord h j p 0 a
  let g := localCoord h j p (k*m*n) b
  have hv : S ⊆ bi 2 := hb.trans (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 2))
  have ha (x) (hx : x ∈ S) : (H s a (j x)).rep (Orbit.select p a) ≠ 0 := (hi _ (hv hx)).1 a
  have hg (x) (hx : x ∈ S) :
      (shift h (↑(k*m*n):ℤ) (H s b) (j x)).rep (Orbit.select ((T h)^[k*m*n] p) b) ≠ 0 := by
    rw [shift_apply,iterate_nat]
    exact (blk.adapt _ _ (ht hx _ (Nat.lt_succ_self _))).1 b
  have he : f = (H s a).localFun j (Orbit.select p a) := by
    unfold f
    rw [localCoord_eq,Nat.cast_zero,shift_zero,Function.iterate_zero_apply]
  rw [integral_chart h _ _ hj hs.measurableSet (hv.trans hu) ha hg,← he,← localCoord_eq]
  have hbnd (x) (hx : x ∈ S) : cross f g x ≤
      2 * δ^2 * (‖d g 0 x‖^2 + ‖d g 1 x‖^2) :=
    cross_bound (init_deriv h hj hu hi (hb hx) a) _
  have henergy := final_energy blk hj hu hi hs hb ht b
  have hint (i : Digit) : IntegrableOn (fun x => ‖d g i x‖^2) S := (henergy i).1
  have hh : IntegrableOn (cross f g) S := by
    apply ContinuousOn.integrableOn_compact hs
    intro x hx
    have hf : AnalyticAt ℂ f x := local_analytic (p := p) (n := 0)
      (hj.analytic _ (hu (hv hx))) (hi _ (hv hx)).1 a
    have hg' : AnalyticAt ℂ g x := local_analytic (p := p) (n := k*m*n)
      (hj.analytic _ (hu (hv hx))) (blk.adapt _ _ (ht hx _ (Nat.lt_succ_self _))).1 b
    exact (cross_cont hf hg').continuousWithinAt
  apply le_trans (setIntegral_mono_on hh (((hint 0).add (hint 1)).const_mul _)
    hs.measurableSet hbnd)
  rw [integral_const_mul,integral_add' (hint 0) (hint 1)]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add (henergy 0).2 (henergy 1).2)
    (by positivity))
  exact le_of_eq (by unfold localCost; ring)

end K3HermanRings.Slicing
end
