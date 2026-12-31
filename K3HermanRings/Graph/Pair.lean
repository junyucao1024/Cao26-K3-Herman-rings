module

public import K3HermanRings.Graph.Exhaustion
import Mathlib.Tactic

/-! # The two graphs of each of the two projections -/

@[expose] public noncomputable section

namespace K3HermanRings.Graph

open Model Metric Filter
open scoped Topology

structure Charts where
  low : Section
  high : Section

def base (side : Side) (x y : CPhase) :=
  match side with
  | .xz => x
  | .yw => y

structure PairAt (v : Param) (side : Side) (a : Phase) (ε : ℝ) (G : Charts) (p : Params) :
    Prop where
  lo : Slice 2 (value G.low) p
  hi : Slice 2 (value G.high) p
  analytic_lo : ∀ z ∈ Strip 2, AnalyticAt ℂ G.low (extend p,z)
  analytic_hi : ∀ z ∈ Strip 2, AnalyticAt ℂ G.high (extend p,z)
  near_lo : ∀ z ∈ Strip 2, value G.low p z ∈ ball 0 ε
  near_hi : ∀ z ∈ Strip 2, value G.high p z ∈ ball (cpx a) ε
  solves_lo : ∀ z ∈ Strip 2, system v side ((extend p,z),value G.low p z) = 0
  solves_hi : ∀ z ∈ Strip 2, system v side ((extend p,z),value G.high p z) = 0
  exhaustive : ∀ x ∈ Strip 2, ∀ y ∈ Strip 2, angles (smooth v p) x y = 0 ↔
    wind (x-y) = wind (value G.low p (base side x y)) ∨
    wind (x-y) = wind (value G.high p (base side x y))

def AtCenter (G : Charts) (b : Phase) :=
  ∀ z ∈ Strip 2, value G.low (0,b) z = 0 ∧ value G.high (0,b) z = cpx b

variable {a : Phase} {r t ε : ℝ} {p : Params} {v : Param} {side : Side} {G : Charts}

theorem strip_difference {x y : CPhase} (hx : x ∈ Strip 2) (hy : y ∈ Strip 2) :
    x - y ∈ Strip 4 := by
  intro i
  rw [Pi.sub_apply,Complex.sub_im]
  exact (abs_sub _ _).trans_lt (by linarith [hx i, hy i])

theorem system_base (hp : p.2 ∈ window) (x y : CPhase) :
    system v side ((extend p,base side x y),x-y) = 0 ↔ angles (smooth v p) x y = 0 := by
  rw [system_iff v side hp]
  cases side <;> simp [base,first,second]

theorem pairAt (hp : p.2 ∈ window)
    (hl : SectionAt (system v side) 0 r 2 G.low p)
    (hh : SectionAt (system v side) (cpx a) t 2 G.high p)
    (hr : r < ε) (ht : t < ε)
    (hb : ∀ z ∈ Strip 2, ∀ d ∈ Strip 4, system v side ((extend p,z),d) = 0 → InBalls a r t d) :
    PairAt v side a ε G p := by
  refine ⟨hl.slice,hh.slice,hl.analytic,hh.analytic,fun z hz => ball_subset_ball hr.le (hl.near z hz),
    fun z hz => ball_subset_ball ht.le (hh.near z hz),hl.root,hh.root,?_⟩
  intro x hx y hy
  let z := base side x y
  have hz : z ∈ Strip 2 := by cases side <;> first | exact hx | exact hy
  rw [← system_base (side := side) hp]
  constructor
  · intro he
    obtain ⟨k,hk⟩ := hb z hz (x-y) (strip_difference hx hy) he
    have he' := (system_turn v side hp z (x-y) k).mpr he
    rcases hk with hk|hk
    · left
      rw [hl.only z hz _ hk he', wind_turn]
    · right
      rw [hh.only z hz _ hk he', wind_turn]
  · rintro (h|h)
    · exact (system_wind v side hp h).mpr (hl.root z hz)
    · exact (system_wind v side hp h).mpr (hh.root z hz)

theorem charts (v : Param) (side : Side) (ha : a ∈ window) (he : 0 < ε) :
    ∃ G, (∀ᶠ p in 𝓝 ((0:ℝ),a), PairAt v side a ε G p) ∧ ∀ᶠ b in 𝓝 a, AtCenter G b := by
  obtain ⟨L,r,hr,hr',hL⟩ := sections (x := 0) (system_periodic v side)
    (system_compatible v side) 2 he (system_simple v side ha (Or.inl cpx_zero))
  rw [cpx_zero] at hL
  obtain ⟨H,t,ht,ht',hH⟩ := sections (system_periodic v side)
    (system_compatible v side) 2 he (system_simple v side ha (Or.inr rfl))
  refine ⟨⟨L,H⟩,?_,?_⟩
  · have hw : ∀ᶠ p : Params in 𝓝 (0,a), p.2 ∈ window :=
      continuousAt_snd.preimage_mem_nhds (window_open.mem_nhds ha)
    filter_upwards [hw,hL,hH, near_balls v side ha hr ht] with p hp hl hh hb
    exact pairAt hp hl hh hr' ht' hb
  · have hc : ContinuousAt (fun b : Phase => ((0:ℝ),b)) a := by fun_prop
    have hB : ∀ᶠ b in 𝓝 a, cpx b ∈ ball (cpx a) t :=
      (show ContinuousAt cpx a by fun_prop).preimage_mem_nhds (ball_mem_nhds _ ht)
    filter_upwards [hc.tendsto.eventually (hL.and hH),hB] with b h hb
    intro z hz
    exact ⟨h.1.only z hz 0 (mem_ball_self hr) (by rw [system_center]; simp),
      h.2.only z hz _ hb (by rw [system_center]; simp)⟩

end K3HermanRings.Graph
end
