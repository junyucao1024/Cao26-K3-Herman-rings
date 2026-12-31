module

public import K3HermanRings.Strip.Basic
public import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic

/-!
# Uniform uniqueness for analytic implicit graphs

All central solutions in this lemma have the same last coordinate.
That coordinate is a difference of two angles in the application.
This makes one fixed neighborhood suffice for patching the local solutions.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Graph

open Set Filter Metric
open scoped Topology ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {F : E × CPhase → CPhase} {d : CPhase} {x : E}

structure Simple (F : E × CPhase → CPhase) (x : E) (d : CPhase) : Prop where
  analytic : AnalyticAt ℂ F (x,d)
  zero : F (x,d) = 0
  vertical : (fderiv ℂ (fun y => F (x,y)) d).IsInvertible

theorem Simple.local_graph (h : Simple F x d) :
    ∃ g : E → CPhase, AnalyticAt ℂ g x ∧ g x = d ∧
      (∀ᶠ y in 𝓝 (x,d), F y = 0 ↔ g y.1 = y.2) ∧
      ∀ᶠ w in 𝓝 x, F (w,g w) = 0 := by
  have hc : ContDiffAt ℂ ω F (x,d) := h.analytic.contDiffAt
  have hne : (ω : ℕ∞ω) ≠ 0 := by simp
  have he : fderiv ℂ (fun y => F (x,y)) d =
      (fderiv ℂ F (x,d)).comp (ContinuousLinearMap.inr ℂ E CPhase) :=
    (h.analytic.differentiableAt.hasFDerivAt.comp d (hasFDerivAt_prodMk_right x d)).fderiv
  have hi := h.vertical
  rw [he] at hi
  refine ⟨hc.implicitFunction hne hi,(hc.contDiffAt_implicitFunction hne hi).analyticAt,
    hc.implicitFunction_apply_self hne hi, ?_, ?_⟩
  · simpa only [h.zero] using hc.eventually_apply_eq_iff_implicitFunction hne hi
  · simpa only [h.zero] using hc.eventually_apply_implicitFunction hne hi

def UniqueNear (F : E × CPhase → CPhase) (d : CPhase) (r : ℝ) (x : E) : Prop :=
  ∀ y ∈ ball d r, ∀ z ∈ ball d r, F (x,y) = 0 → F (x,z) = 0 → y = z

theorem uniform_unique {K : Set E} (hK : IsCompact K) (h : ∀ x ∈ K, Simple F x d) :
    ∃ r > (0:ℝ), ∀ x ∈ K, ∀ᶠ w in 𝓝 x, UniqueNear F d r w := by
  let S := {p : E × CPhase × CPhase |
    F (p.1,p.2.1) = 0 → F (p.1,p.2.2) = 0 → p.2.1 = p.2.2}
  have hh : S ∈ 𝓝ˢ K ×ˢ 𝓝 (d,d) := by
    apply hK.mem_nhdsSet_prod_of_forall
    intro x hx
    obtain ⟨g,_,_,he,_⟩ := (h x hx).local_graph
    rw [← nhds_prod_eq]
    have h₁ : ContinuousAt (fun p : E × CPhase × CPhase => (p.1,p.2.1)) (x,d,d) := by fun_prop
    have h₂ : ContinuousAt (fun p : E × CPhase × CPhase => (p.1,p.2.2)) (x,d,d) := by fun_prop
    filter_upwards [h₁.tendsto.eventually he,h₂.tendsto.eventually he] with p hp hq
    exact fun h₃ h₄ => (hp.mp h₃).symm.trans (hq.mp h₄)
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp hh
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨r,hr,fun x hx => ?_⟩
  filter_upwards [mem_nhdsSet_iff_forall.mp hU x hx] with w hw
  intro y hy z hz
  have hmem : (y,z) ∈ V := hrV (by rw [mem_ball,Prod.dist_eq,max_lt_iff]; exact ⟨hy,hz⟩)
  exact hUV (show (w,y,z) ∈ U ×ˢ V from ⟨hw,hmem⟩)

open Classical in
def branch (F : E × CPhase → CPhase) (d : CPhase) (r : ℝ) (w : E) : CPhase :=
  if h : ∃ y ∈ ball d r, F (w,y) = 0 then h.choose else d

structure Patch (F : E × CPhase → CPhase) (d : CPhase) (r : ℝ) (w : E) : Prop where
  analytic : AnalyticAt ℂ (branch F d r) w
  near : branch F d r w ∈ ball d r
  root : F (w,branch F d r w) = 0
  unique : UniqueNear F d r w

theorem Simple.patch (h : Simple F x d) {r : ℝ} (hr : 0 < r)
    (hu : ∀ᶠ w in 𝓝 x, UniqueNear F d r w) :
    ∀ᶠ w in 𝓝 x, Patch F d r w := by
  obtain ⟨g,hg,he,_,hzero⟩ := h.local_graph
  have hn : ∀ᶠ w in 𝓝 x, g w ∈ ball d r :=
    hg.continuousAt.tendsto.eventually (by rw [he]; exact ball_mem_nhds _ hr)
  have heq : branch F d r =ᶠ[𝓝 x] g := by
    filter_upwards [hu,hn,hzero] with w hw hm hz
    have h' : ∃ y ∈ ball d r, F (w,y) = 0 := ⟨g w,hm,hz⟩
    rw [branch,dite_eq_left h']
    exact hw _ h'.choose_spec.1 _ hm h'.choose_spec.2 hz
  have hb := hg.congr heq.symm
  filter_upwards [hu,hn,hzero,heq,hb.eventually_analyticAt] with w hw hm hz hwg hbw
  exact ⟨hbw,hwg.symm ▸ hm,by rw [hwg]; exact hz,hw⟩

end K3HermanRings.Graph
end
