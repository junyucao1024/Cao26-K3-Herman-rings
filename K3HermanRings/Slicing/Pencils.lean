module

public import K3HermanRings.Slicing.Fubini
import Mathlib.Tactic

/-! # Slicing the four iterated coordinate pencils -/

@[expose] public noncomputable section

namespace K3HermanRings.Slicing

open Metric Set Calculus Reparam MeasureTheory Projective Intersection Pencil
  Penteract Deck K3HermanRings.Lattice Orbit
open scoped Real

variable {s : Param} {j : CPhase → Surface s} {U S : Set CPhase}
  {p : Surface s} {h : Good s} {L δ ε : ℝ} {k m n : ℕ}

def localCoord (h : Good s) (j : CPhase → Surface s) (p : Surface s) (n : ℕ) (a : Ax)
    (x : CPhase) := read (Orbit.select ((T h)^[n] p)) ((T h)^[n] (j x)) a

theorem localCoord_eq (h : Good s) (j : CPhase → Surface s) (p : Surface s) (n : ℕ) (a : Ax) :
    localCoord h j p n a =
      (shift h n (H s a)).localFun j (Orbit.select ((T h)^[n] p) a) := by
  ext1 x
  simp only [Function.comp_apply,localCoord,Orbit.read,localFun,shift_apply,iterate_nat]

theorem local_analytic {x} (hj : HolAt j x)
    (hp : Fit (Orbit.select ((T h)^[n] p)) ((T h)^[n] (j x))) (a) :
    AnalyticAt ℂ (localCoord h j p n a) x := by
  rw [localCoord_eq]
  exact Pencil.hol _ hj (by rw [shift_apply,iterate_nat]; exact hp a)

theorem outer_slice {w z : ℂ} (hw : w ∈ unit.inner) (hz : z ∈ unit.outer) (i : Digit) :
    slice i w z ∈ bi 2 := by
  have hv : ‖w‖ ≤ 1 := by simpa [Disk.inner,unit] using hw
  exact (slice_mem i (by norm_num : (0:ℝ) ≤ 2)).mpr
    ⟨by linarith,by simpa [Disk.outer,unit] using hz⟩

theorem slice_curve (h : Good s) (hj : Chart U j) (hu : bi 2 ⊆ U) (i : Digit)
    {w} (hw : w ∈ unit.inner) : Curve (T h) (j ∘ slice i w) := by
  intro n z hz b hb a
  let P := shift h n (H s a)
  have he : (fun v => read b ((T h)^[n] ((j ∘ slice i w) v)) a) =
      P.localFun j (b a) ∘ slice i w := by
    ext1 v
    simp only [Function.comp_apply,Orbit.read,P,localFun,shift_apply,iterate_nat]
  rw [he]
  have ha : (P (j (slice i w z))).rep (b a) ≠ 0 := by
    rw [show P = shift h n (H s a) from rfl,shift_apply,iterate_nat]
    exact hb a
  exact (P.hol (hj.analytic _ (hu (outer_slice hw hz i))) ha).comp (slice_hol i w z)

theorem init_deriv (h : Good s) (hj : Chart U j) (hu : bi 2 ⊆ U)
    (hi : ∀ y ∈ bi 2, near p (j y) δ) {x} (hx : x ∈ bi 1) (a : Ax) (i : Digit) :
    ‖d (localCoord h j p 0 a) i x‖ ≤ δ := by
  let w := x (i+1)
  have hw : w ∈ unit.inner := by simpa [w,unit,Disk.inner] using (mem_bi zero_le_one).mp hx (i+1)
  have hz : x i ∈ unit.inner := by simpa [unit,Disk.inner] using (mem_bi zero_le_one).mp hx i
  have he : slice i w (x i) = x := by
    ext l
    fin_cases i <;> fin_cases l <;> norm_num [w,slice,e]
  have hc : Controlled (T h) (j ∘ slice i w) p δ 0 unit :=
    ⟨Subset.rfl,fun z hz' => hi _ (outer_slice hw hz' i)⟩
  have hh : ‖deriv (localCoord h j p 0 a ∘ slice i w) (x i)‖ ≤ δ / unit.r :=
    hc.bound (slice_curve h hj hu i hw) hz a
  have hy := outer_slice hw (unit.inner_outer hz) i
  rw [line_deriv (local_analytic (h := h) (n := 0) (p := p)
    (hj.analytic _ (hu hy)) (hi _ hy).1 a),he] at hh
  simpa [unit] using hh

theorem final_energy (blk : Block (T h) L k m δ ε) (hj : Chart U j) (hu : bi 2 ⊆ U)
    (hi : ∀ y ∈ bi 2, near p (j y) δ) (hs : IsCompact S) (hb : S ⊆ bi 1)
    (ht : MapsTo j S (bowen (T h) ε (k*m*n+1) p)) (a : Ax) (i : Digit) :
    IntegrableOn (fun x => ‖d (localCoord h j p (k*m*n) a) i x‖^2) S ∧
    ∫ x in S, ‖d (localCoord h j p (k*m*n) a) i x‖^2 ≤
      π * (cost k m L ^ n * (π * (allowance k * δ)^2)) := by
  let f := localCoord h j p (k*m*n) a
  have ha (x) (hx : x ∈ S) : AnalyticAt ℂ f x :=
    local_analytic (hj.analytic _ (hu (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 2) (hb hx))))
      (blk.adapt _ _ (ht hx _ (Nat.lt_succ_self _))).1 a
  have hc : ContinuousOn (fun x => ‖d f i x‖^2) S := fun x hx =>
    (((cd_d (n := 1) (ha x hx) i).continuousAt.norm.pow 2)).continuousWithinAt
  refine ⟨hc.integrableOn_compact hs,integrate i hs hb hc (fun _ _ => sq_nonneg _) ?_⟩
  intro w hw
  have hm := hs.measurableSet.preimage
    ((continuous_iff_continuousAt.mpr (fun z => (slice_hol i w z).continuousAt)).measurable)
  have hv : (slice i w) ⁻¹' S ⊆ unit.inner := fun _ hz => by
    simpa [Disk.inner,unit] using ((slice_mem i zero_le_one).mp (hb hz)).2
  have hh := (blk.energy (slice_curve h hj hu i hw) (fun z hz => hi _ (outer_slice hw hz i))
    n a hm hv (fun _ hz => ht hz)).2
  refine le_trans (le_of_eq (setIntegral_congr_fun hm ?_)) hh
  intro z hz
  exact (congrArg (fun t : ℂ => ‖t‖^2) (line_deriv (i := i) (w := w) (z := z) (ha _ hz))).symm

end K3HermanRings.Slicing
end
