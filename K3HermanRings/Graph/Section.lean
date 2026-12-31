module

public import K3HermanRings.Graph.Periodic
import Mathlib.Tactic

/-! # Analytic sections on a whole strip with real parameters -/

@[expose] public noncomputable section

namespace K3HermanRings.Graph

open Filter Metric
open scoped Topology

abbrev Section := InputSpace → CPhase

def value (G : Section) (p : Params) (z : CPhase) := G (extend p,z)

/-- The last clause gives uniqueness at each base point in one fixed ball. -/
structure SectionAt (F : System) (d : CPhase) (r s : ℝ) (G : Section) (p : Params) : Prop where
  slice : Slice s (value G) p
  analytic : ∀ z ∈ Strip s, AnalyticAt ℂ G (extend p,z)
  near : ∀ z ∈ Strip s, value G p z ∈ ball d r
  root : ∀ z ∈ Strip s, F ((extend p,z),value G p z) = 0
  only : ∀ z ∈ Strip s, ∀ y ∈ ball d r, F ((extend p,z),y) = 0 → value G p z = y

variable {F : System} {a : Params} {x : Phase} {r s ε : ℝ}

theorem sectionAt (hF : Invariant F) (hR : Compatible F) {p : Params}
    (h : ∀ z ∈ Strip s, Patch F (cpx x) r (extend p,z)) :
    SectionAt F (cpx x) r s (branch F (cpx x) r) p := by
  let G := branch F (cpx x) r
  refine ⟨⟨⟨?_,?_⟩,?_,?_⟩,fun z hz => (h z hz).analytic,fun z hz => (h z hz).near,
    fun z hz => (h z hz).root,?_⟩
  · intro z hz
    exact ((h z hz).analytic.differentiableAt.comp z
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) (extend p) z).differentiableAt).differentiableWithinAt
  · intro i z _
    have he : turn (Pi.single i 1) = Pi.single i 1 := by ext j; simp [turn,Pi.single_apply]
    rw [← he]
    exact hF.period (Pi.single i 1) (cpx x) r (extend p,z)
  · intro z hz
    have hw := h (star z) (strip_star hz)
    refine hw.unique _ hw.near _ ?_ hw.root ?_
    · have hh := (h z hz).near
      change star (G (extend p,z)) ∈ ball (cpx x) r
      rw [mem_ball, ← star_cpx x, dist_star_star]
      exact hh
    · rw [hR, value, (h z hz).root, star_zero]
  · intro z hz
    exact (h z hz).analytic.continuousAt.comp_of_eq
      (show ContinuousAt (fun w : Params × CPhase => (extend w.1,w.2)) (p,z) by fun_prop) rfl
  · intro z hz y hy he
    exact (h z hz).unique _ (h z hz).near y hy (h z hz).root he

/-- Solve simultaneously for all angles, with any specified upper
bound on the allowed displacement. -/
theorem sections (hF : Invariant F) (hR : Compatible F) (s : ℝ)
    (he : 0 < ε) (hsim : ∀ z, Simple F (extend a,z) (cpx x)) :
    ∃ G : Section, ∃ r, 0 < r ∧ r < ε ∧
      ∀ᶠ p in 𝓝 a, SectionAt F (cpx x) r s G p := by
  obtain ⟨r,hr,hr',h⟩ := uniform_patch hF s he hsim
  exact ⟨_,r,hr,hr',h.mono (fun _ h' => sectionAt hF hR h')⟩

end K3HermanRings.Graph
end
