module

public import K3HermanRings.Graph.Return
public import K3HermanRings.Central.Real
import Mathlib.Tactic

/-! # Periodic displacements on the real tori -/

@[expose] public noncomputable section

namespace K3HermanRings.Smoothing

open Projective Model Penteract Graph Deck Set Filter Metric
open scoped Topology Real



def pick (G : Charts) (b : Bool) : Section := if b then G.high else G.low

def shiftLift (G : Charts) (b : Bool) (p : Params) (x : Phase) :=
  real (value (pick G b) p (cpx x))

def delta (G : Charts) (b : Bool) (p : Params) (x : TwoTorus) :=
  tor (shiftLift G b p (Function.surjInv surjective_tor x))

variable {a : Phase} {p : Params} {G : Charts} {v : Param} {side : Side} {ε : ℝ}
  (h : PairAt v side a ε G p) (b : Bool)

include h

theorem slice : Slice 2 (value (pick G b)) p := by
  cases b
  · exact h.lo
  exact h.hi

theorem analytic (z : CPhase) (hz : z ∈ Strip 2) :
    AnalyticAt ℂ (pick G b) (extend p,z) := by
  cases b
  · exact h.analytic_lo z hz
  exact h.analytic_hi z hz

theorem cpx_diff (x : Phase) : cpx (shiftLift G b p x) = value (pick G b) p (cpx x) := by
  have he := (slice h b).real _ (cpx_mem (by norm_num : (0:ℝ)<2) x)
  rw [star_cpx] at he
  exact (real_iff _).mp he.symm

theorem diff_equal {x y : Phase} (he : tor x = tor y) :
    shiftLift G b p x = shiftLift G b p y := by
  obtain ⟨k,hk⟩ := (wind_eq _ _).1 ((wind_cpx_iff _ _).2 he)
  rw [shiftLift,hk,(slice h b).regular.turn_eq (cpx_mem (by norm_num) y)]
  rfl

theorem delta_tor (x : Phase) : delta G b p (tor x) = tor (shiftLift G b p x) :=
  congrArg tor (diff_equal h b (Function.surjInv_eq _ _))

theorem delta_exp (x : Phase) :
    phaseExp (delta G b p (tor x)) = wind (value (pick G b) p (cpx x)) := by
  rw [delta_tor h,phaseExp_tor,cpx_diff h]

theorem delta_cont : Continuous (delta G b p) := by
  rw [(isOpenMap_tor.isQuotientMap continuous_tor surjective_tor).continuous_iff]
  simp only [Function.comp_def,delta_tor h,shiftLift]
  apply continuous_tor.comp
  apply continuous_real.comp
  refine continuous_iff_continuousAt.mpr fun x => ?_
  exact ((slice h b).regular.hol.continuousOn.continuousAt
    ((strip_open _).mem_nhds (cpx_mem (by norm_num) x))).comp (f := cpx)
      continuous_cpx.continuousAt

omit h in
theorem centered (ha : AtCenter G a) (x : TwoTorus) :
    delta G b (0,a) x = if b then tor a else 0 := by
  obtain ⟨hl,hh⟩ := ha _ (cpx_mem (by norm_num) (Function.surjInv surjective_tor x))
  cases b <;> simp [delta,shiftLift,pick,hl,hh,show real 0 = 0 by rfl]

theorem graph_criterion (x y : TwoTorus) :
    (Central.angular x,Central.angular y) ∈ locus (smooth v p) ↔
      ∃ b, x-y = delta G b p (match side with | .xz => x | .yw => y) := by
  obtain ⟨x,rfl⟩ := surjective_tor x
  obtain ⟨y,rfl⟩ := surjective_tor y
  rw [Central.angular_tor,Central.angular_tor,dirs_locus,
    h.exhaustive _ (cpx_mem (by norm_num) _) _ (cpx_mem (by norm_num) _)]
  have he (u : Phase) (b : Bool) : wind (cpx x-cpx y) = wind (value (pick G b) p (cpx u)) ↔
      tor x - tor y = delta G b p (tor u) := by
    rw [← delta_exp h,← cpx_sub,← phaseExp_tor,tor_sub,phaseExp_injective.eq_iff]
  rw [Bool.exists_bool]
  cases side
  · exact or_congr (he x false) (he x true)
  exact or_congr (he y false) (he y true)

end K3HermanRings.Smoothing
end
