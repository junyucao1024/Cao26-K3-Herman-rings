module

public import K3HermanRings.Green.Vanishing
public import K3HermanRings.Orbit.Immersion
import Mathlib.Tactic

/-! # Strict positivity of the polarization and local domination -/

@[expose] public noncomputable section

namespace K3HermanRings.Green

open Projective Geometry Model Penteract Deck Intersection Pencil Set Filter Calculus MeasureTheory
  K3HermanRings.Lattice Residue Volume Picard
open scoped Topology Real ContDiff

variable {s : Param}

open Metric TauCeti Complex

variable (h : Good s) {U K : Set CPhase} {j : CPhase → Surface s} {x : CPhase}

theorem definite (hj : Chart U j) (hx : x ∈ U) {v : CPhase} (hv : v ≠ 0) :
    0 < densityAt h 0 j v x := by
  have ht : ∃ i, (H s i).normSq j x v ≠ 0 := by
    obtain ⟨d,hd⟩ := Orbit.choose (j x)
    by_contra! hn
    apply hv
    apply Orbit.immersion h hj hx hd.fit
    intro i
    have he := hn i
    rw [(H s i).norm_eq (hj.analytic _ hx) (hd.fit i)] at he
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp he).resolve_left (density_pos _).ne'))
  obtain ⟨i,hi⟩ := ht
  have hn (k : Ax) : 0 ≤ (H s k).normSq j x v := norm_pos _ (hj.analytic _ hx) _
  simp only [densityAt,shift_zero]
  exact Finset.sum_pos' (fun k _ => hn k) ⟨i,Finset.mem_univ _,lt_of_le_of_ne (hn i) (Ne.symm hi)⟩

theorem joint_lap {F : Potential} (hF : ContDiffAt ℝ 2 F x) (v : CPhase) :
    ContinuousAt (fun z : CPhase × CPhase => lap F z.1 z.2) (x,v) := by
  have hc := (hF.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero
  have hd := hc.comp (f := Prod.fst) (continuousAt_fst (p := (x,v)))
  have hv : ContinuousAt (Prod.snd : CPhase × CPhase → CPhase) (x,v) := continuousAt_snd
  have hi := (continuousAt_const (y := I)).smul hv
  simp only [lap,re_leviForm_apply]
  exact (((hd.clm_apply hv).clm_apply hv).add ((hd.clm_apply hi).clm_apply hi)).div_const _

theorem joint_pencil (P : Pencil s) (hj : Chart U j) (hx : x ∈ U) (v : CPhase) :
    ContinuousAt (fun z : CPhase × CPhase => P.normSq j z.1 z.2) (x,v) := by
  have hi := digit_ne (P (j x))
  apply (joint_lap (P.phi_cd (hj.analytic _ hx) hi) v).congr
  have he := ((P.lift (hj.analytic _ hx)).choose_spec.cont).eventually (nonvanishing hi)
  filter_upwards [(continuousAt_fst (p := (x,v))).eventually ((hj.domain.eventually_mem hx).and he)]
    with y hy
  exact (P.norm_local (hj.analytic _ hy.1) hy.2 _).symm

theorem joint_density (hj : Chart U j) (hx : x ∈ U) (v : CPhase) :
    ContinuousAt (fun z : CPhase × CPhase => densityAt h 0 j z.2 z.1) (x,v) := by
  simp only [densityAt,shift_zero]
  exact tendsto_finsetSum _ (fun i _ => (joint_pencil (H s i) hj hx v).tendsto)

theorem scale_density (hj : Chart U j) (hx : x ∈ U) (c : ℂ) (v : CPhase) :
    densityAt h 0 j (c • v) x = ‖c‖^2 * densityAt h 0 j v x := by
  simp only [densityAt,shift_zero,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (H s i).form.scale hj hx c v

end K3HermanRings.Green
end
