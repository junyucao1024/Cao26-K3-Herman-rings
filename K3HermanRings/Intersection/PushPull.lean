module

public import K3HermanRings.Intersection.Metric
import Mathlib.Tactic

/-!
# The two deck transformations on the ambient divisor classes

We prove the pullback formulas modulo exact forms, before pairing
against any test class. The identity holds on ramification as well.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Intersection

open Projective Penteract Deck Filter Calculus TauCeti Pencil
open scoped Topology

variable {s : Param} {j : CPhase → Surface s} {z : CPhase}

def logSize (X : CPhase → Vec) := fun z => Real.log (size (X z))

theorem cd_size {X : CPhase → Vec} (ha : AnalyticAt ℂ X z) (hn : X z ≠ 0) :
    ContDiffAt ℝ 2 (logSize X) z :=
  ((((analytic_eval ha 0).contDiffAt.restrict_scalars ℝ).norm_sq ℝ).add
    (((analytic_eval ha 1).contDiffAt.restrict_scalars ℝ).norm_sq ℝ)).log (size_pos hn).ne'

theorem norm_lift {X : CPhase → Vec} {P : Pencil s} (hx : Lifts X (P ∘ j) z)
    (v : CPhase) : lap (logSize X) z v = P.normSq j z v := by
  unfold Pencil.normSq lap phi localFun index logSize
  rw [hx.potential (digit_ne (P (j z)))]

theorem relation_A (h : Good s) (i : Digit) (hj : HolAt j z) :
    ContDiffAt ℝ 2 (defect h i ∘ j) z ∧ ∀ v,
      lap (defect h i ∘ j) z v = (left s i).normSq j z v +
        (left s i).normSq (A h ∘ j) z v -
        (2 * (right s 0).normSq j z v + 2 * (right s 1).normSq j z v) := by
  obtain ⟨X,Z,Y,hx,hz,hy,hF⟩ := local_frames h i hj
  obtain ⟨a,ha,hn,he⟩ := local_ratio hx hz hy hF
  have h₀ := hF.self_of_nhds
  let f (l : Digit) (t) := Y t l
  let L (l : Digit) := logSize (f l)
  let R (t) := Real.log (‖a t‖^2)
  have hd : ContDiffAt ℝ 2 R z :=
    ((ha.contDiffAt.restrict_scalars ℝ).norm_sq ℝ).log (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
  have cd (l : Digit) : ContDiffAt ℝ 2 (L l) z :=
    cd_size (analytic_eval hy l) (h₀.valid l)
  have cx := cd_size hx h₀.nx
  have cz := cd_size hz h₀.ny
  have cl (l) : ContDiffAt ℝ 2 ((2:ℝ) • L l) z := contDiffAt_const.smul (cd l)
  have hr : ContDiffAt ℝ 2 ((2:ℝ) • L 0 + (2:ℝ) • L 1) z := (cl 0).add (cl 1)
  have hc : ContDiffAt ℝ 2 (logSize X + logSize Z) z := cx.add cz
  have he' : defect h i ∘ j =ᶠ[𝓝 z]
      logSize X + logSize Z - ((2:ℝ) • L 0 + (2:ℝ) • L 1) + R := he
  have hd' : ContDiffAt ℝ 2 (logSize X + logSize Z - ((2:ℝ) • L 0 + (2:ℝ) • L 1)) z :=
    hc.sub hr
  refine ⟨(hd'.add hd).congr_of_eventuallyEq he',?_⟩
  intro v
  have hX : Lifts X (left s i ∘ j) z := ⟨hx,hF.mono fun _ hh => ⟨hh.nx,hh.first⟩⟩
  have hZ : Lifts Z (left s i ∘ (A h ∘ j)) z := ⟨hz,hF.mono fun _ hh => ⟨hh.ny,hh.second⟩⟩
  have hY (l) : Lifts (f l) (right s l ∘ j) z :=
    ⟨analytic_eval hy l,hF.mono fun _ hh => ⟨hh.valid l,congrFun hh.fixed l⟩⟩
  have hL (l) : lap (L l) z v = (right s l).normSq j z v := norm_lift (hY l) v
  have hR : lap R z v = 0 := by
    rw [lap,show leviForm R z = 0 from leviForm_log_norm_sq_eq_zero ha.contDiffAt hn]
    rfl
  calc
    _ = lap (logSize X + logSize Z - ((2:ℝ) • L 0 + (2:ℝ) • L 1) + R) z v :=
      congrArg (fun M : CPhase →ₗ⋆[ℂ] CPhase →ₗ[ℂ] ℂ => (M v v).re)
        (leviForm_congr_of_eventuallyEq he')
    _ = _ := by
      rw [lap_add hd' hd,lap_sub hc hr,lap_add cx cz,lap_add (cl 0) (cl 1),lap_smul,lap_smul,
        norm_lift hX,norm_lift hZ,hL,hL,hR,add_zero]

theorem smooth_A (h : Good s) (i : Digit) : Smooth (defect h i) :=
  fun _ _ hj x hx => (relation_A h i (hj.analytic x hx)).1

def defectB (h : Good s) (i : Digit) := defect h.transpose i ∘ interchange s

theorem smooth_B (h : Good s) (i : Digit) : Smooth (defectB h i) :=
  (smooth_A h.transpose i).pre (A := switch s) (interchange_regular s) (restore_regular s)

theorem relation_B (h : Good s) (i : Digit) (hj : HolAt j z) (v : CPhase) :
    lap (defectB h i ∘ j) z v = (right s i).normSq j z v +
      (right s i).normSq (B h ∘ j) z v -
      (2 * (left s 0).normSq j z v + 2 * (left s 1).normSq j z v) :=
  (relation_A h.transpose i (hj.post (interchange_regular s))).2 v

end K3HermanRings.Intersection
end
