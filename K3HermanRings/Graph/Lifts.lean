module

public import K3HermanRings.Graph.Select
import Mathlib.Tactic

/-!
# Ordered lifts on the two sheets

The first lift has coordinates (x(z), y(z)). The second has coordinates
(x(z+a), y(z)). They agree over the second projection. After one more
exchange they agree over the first projection.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Graph.Selected

open Model Herman Penteract

variable (D : Selected)

def s := smooth D.S.v D.p
def a := D.S.a
def r := D.ρ/2
def x := liftMap D.u
def y (z : CPhase) := D.S.other D.p (D.x z)
def advance (z : CPhase) := D.x (z + cpx D.a)

theorem good_s : Good D.s := D.good
theorem dc_a : DC D.γ D.a := D.dc
theorem pos : 0 < D.r := half_pos D.width

variable {z w : CPhase}

theorem x_small (hz : z ∈ Strip D.r) : D.x z ∈ Strip 1 :=
  strip_add hz (D.solution.small z hz) (by unfold r; linarith [D.small])

theorem x_mem (hz : z ∈ Strip D.r) : D.x z ∈ Strip 2 :=
  strip_mono (by norm_num : (1:ℝ) ≤ 2) (D.x_small hz)

theorem y_mem (hz : z ∈ Strip D.r) : D.y z ∈ Strip 2 := D.regular.other_mem (D.x_small hz)

theorem advance_mem (hz : z ∈ Strip D.r) : D.advance z ∈ Strip 2 :=
  D.x_mem (strip_rot hz _)

theorem low (z : CPhase) : D.x z - D.y z = value D.S.left.low D.p (D.x z) := by
  rw [y,Family.other,sub_sub_cancel]

theorem high (hz : z ∈ Strip D.r) :
    D.advance z - D.y z = value D.S.right.high D.p (D.y z) := by
  have he := D.solution.conjugacy hz
  rw [add_zero] at he
  change D.x z + (value D.S.right.high D.p (D.y z) - value D.S.left.low D.p (D.x z) -
    cpx D.a) + cpx D.a = D.advance z at he
  rw [← he,← D.low]
  abel

theorem lift_lo (hz : z ∈ Strip D.r) : angles D.s (D.x z) (D.y z) = 0 := by
  rw [s,← system_base (side := .xz) D.regular.ht,low]
  exact D.regular.xz.solves_lo _ (D.x_mem hz)

theorem lift_hi (hz : z ∈ Strip D.r) : angles D.s (D.advance z) (D.y z) = 0 := by
  rw [s,← system_base (side := .yw) D.regular.ht,D.high hz]
  exact D.regular.yw.solves_hi _ (D.y_mem hz)

theorem separate (hz : z ∈ Strip D.r) (hw : w ∈ Strip D.r) :
    wind (D.x z - D.y z) ≠ wind (D.advance w - D.y w) := by
  rw [D.low,D.high hw]
  exact D.regular.separate _ (D.regular.xz.near_lo _ (D.x_mem hz)) _
    (D.regular.yw.near_hi _ (D.y_mem hw))

theorem x_period (hz : z ∈ Strip D.r) (k : Mode) : D.x (z + turn k) = D.x z + turn k :=
  D.solution.periodic hz k

theorem y_period (hz : z ∈ Strip D.r) (k : Mode) : D.y (z + turn k) = D.y z + turn k := by
  rw [y,D.x_period hz,D.regular.other_turn (D.x_mem hz)]
  rfl

theorem advance_period (hz : z ∈ Strip D.r) (k : Mode) :
    D.advance (z + turn k) = D.advance z + turn k := by
  rw [advance,add_right_comm,D.x_period (strip_rot hz _)]
  rfl

theorem x_analytic : AnalyticOnNhd ℂ D.x (Strip D.r) := D.solution.analytic

theorem y_analytic : AnalyticOnNhd ℂ D.y (Strip D.r) :=
  (D.regular.other_diff.comp D.x_analytic.differentiableOn (fun _ hz => D.x_mem hz)
    ).analyticOnNhd_of_finiteDimensional (strip_open _)

theorem advance_analytic : AnalyticOnNhd ℂ D.advance (Strip D.r) := by
  intro z hz
  have h : AnalyticAt ℂ (fun u => u + cpx D.a) z := analyticAt_id.add analyticAt_const
  exact (D.x_analytic _ (strip_rot hz D.a)).comp (f := fun u => u + cpx D.a) h

theorem x_star (hz : z ∈ Strip D.r) : D.x (star z) = star (D.x z) := by
  rw [x,liftMap,D.solution.real z hz,liftMap,star_add]

theorem y_star (hz : z ∈ Strip D.r) : D.y (star z) = star (D.y z) := by
  rw [y,y,← D.regular.other_star (D.x_mem hz), D.x_star hz]

theorem x_real (u : Phase) : star (D.x (cpx u)) = D.x (cpx u) := by
  rw [← D.x_star (cpx_mem D.pos _),star_cpx]

theorem y_real (u : Phase) : star (D.y (cpx u)) = D.y (cpx u) := by
  rw [← D.y_star (cpx_mem D.pos _),star_cpx]

theorem advance_real (u : Phase) : star (D.advance (cpx u)) = D.advance (cpx u) := by
  simpa [advance] using D.x_real (u+D.a)

theorem onto (x : Phase) : ∃ u, D.x (cpx u) = cpx x := D.solution.onto_real D.width x

theorem advance_onto (x : Phase) : ∃ u, D.advance (cpx u) = cpx x := by
  obtain ⟨u,hu⟩ := D.onto x
  exact ⟨u-D.a,by rw [advance,cpx_sub,sub_add_cancel,hu]⟩

theorem x_inj (hz : z ∈ Strip D.r) (hw : w ∈ Strip D.r)
    (he : wind (D.x z) = wind (D.x w)) : wind z = wind w := by
  obtain ⟨k,hk⟩ := (wind_eq _ _).mp he
  rw [← D.x_period hw] at hk
  exact (wind_eq _ _).mpr ⟨k,D.solution.inj hz (strip_turn hw k) hk⟩

theorem advance_inj (hz : z ∈ Strip D.r) (hw : w ∈ Strip D.r)
    (he : wind (D.advance z) = wind (D.advance w)) : wind z = wind w := by
  have hh := D.x_inj (strip_rot hz D.a) (strip_rot hw D.a) he
  simpa using wind_sub_cancel hh (show wind (cpx D.a) = wind (cpx D.a) from rfl)

end K3HermanRings.Graph.Selected
end
