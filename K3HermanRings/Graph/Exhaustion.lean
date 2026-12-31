module

public import K3HermanRings.Graph.Roots
import Mathlib.Tactic

/-!
# Exhaustion of all solutions in the strip

Every root of the central system projects to one of two points in
the difference variable. Compactness excludes other roots, including
ones near the boundaries of a fundamental rectangle.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Graph

open Model KAM Metric Filter Set
open scoped Topology

def InBalls (a : Phase) (r t : ℝ) (d : CPhase) :=
  ∃ k : Mode, d + turn k ∈ ball 0 r ∪ ball (cpx a) t

variable {a : Phase} {r t : ℝ} (v : Param) (side : Side)

theorem InBalls.central (ha : a ∈ window) (hr : 0 < r) (ht : 0 < t)
    {d : CPhase} (he : products (cpx a) d = 0) : InBalls a r t d := by
  rcases (central_roots ha _).mp he with h|h
  · obtain ⟨k,hk⟩ := (wind_eq _ _).mp h.symm
    exact ⟨k,Or.inl (hk ▸ mem_ball_self hr)⟩
  · obtain ⟨k,hk⟩ := (wind_eq _ _).mp h.symm
    exact ⟨k,Or.inr (hk ▸ mem_ball_self ht)⟩

theorem InBalls.eventually {d : CPhase} (h : InBalls a r t d) :
    ∀ᶠ d' in 𝓝 d, InBalls a r t d' := by
  obtain ⟨k,hk⟩ := h
  have hc : ContinuousAt (fun x => x + turn k) d := continuousAt_id.add continuousAt_const
  exact (hc.tendsto.eventually ((isOpen_ball.union isOpen_ball).eventually_mem hk)).mono
    fun _ h' => ⟨k,h'⟩

theorem InBalls.pull {d : CPhase} {k : Mode} (h : InBalls a r t (d + turn k)) :
    InBalls a r t d := by
  obtain ⟨j,hj⟩ := h
  have he : turn (k+j) = turn k + turn j := by ext; simp [turn]
  exact ⟨k+j,by rw [he,← add_assoc]; exact hj⟩

theorem inside_boxes (ha : a ∈ window) (hr : 0 < r) (ht : 0 < t) :
    ∀ᶠ p in 𝓝 ((0:ℝ),a), ∀ w ∈ fundamentalStrip 2 2 ×ˢ fundamentalStrip 2 4,
      system v side ((extend p,w.1),w.2) = 0 → InBalls a r t w.2 := by
  apply ((isCompact_fundamentalStrip _ _).prod
    (isCompact_fundamentalStrip _ _)).eventually_forall_of_forall_eventually
  rintro ⟨z,d⟩ _
  by_cases hh : products (cpx a) d = 0
  · have hn := (InBalls.central ha hr ht hh).eventually
    have hd : ContinuousAt (fun y : Params × CPhase × CPhase => y.2.2) ((0,a),z,d) :=
      continuousAt_snd.snd
    filter_upwards [hd.tendsto.eventually hn] with _ h
    exact fun _ => h
  · have hd : ContinuousAt
        (fun y : Params × CPhase × CPhase => system v side ((extend y.1,y.2.1),y.2.2))
        ((0,a),z,d) :=
      (system_diff v side).continuous.continuousAt.comp_of_eq
        (show ContinuousAt (fun y : Params × CPhase × CPhase => ((extend y.1,y.2.1),y.2.2))
          ((0,a),z,d) by fun_prop) rfl
    filter_upwards [hd.eventually_ne (by simpa [system_center] using hh)] with _ h
    exact fun he => (h he).elim

theorem near_balls (ha : a ∈ window) (hr : 0 < r) (ht : 0 < t) :
    ∀ᶠ p in 𝓝 ((0:ℝ),a), ∀ z ∈ Strip 2, ∀ d ∈ Strip 4,
      system v side ((extend p,z),d) = 0 → InBalls a r t d := by
  have hw : ∀ᶠ p : Params in 𝓝 (0,a), p.2 ∈ window :=
    continuousAt_snd.preimage_mem_nhds (window_open.mem_nhds ha)
  filter_upwards [inside_boxes v side ha hr ht,hw] with p h hp
  intro z hz d hd he
  obtain ⟨j,hj⟩ := in_box hz
  obtain ⟨k,hk⟩ := in_box hd
  apply InBalls.pull (k := k)
  apply h (z + turn j, d + turn k) ⟨hj,hk⟩
  apply (system_turn v side hp _ _ _).mpr
  exact (system_periodic v side j (extend p,z) d).trans he

end K3HermanRings.Graph
end
