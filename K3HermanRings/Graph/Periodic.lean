module

public import K3HermanRings.Graph.Implicit
public import K3HermanRings.Strip.Families
import Mathlib.Tactic

/-! # From the fundamental rectangle to the full complex strip -/

@[expose] public noncomputable section

namespace K3HermanRings.Graph

open KAM Set Filter Metric
open scoped Topology ContDiff

abbrev Params := ℝ × Phase
abbrev CParams := ℂ × CPhase
abbrev InputSpace := CParams × CPhase
abbrev System := InputSpace × CPhase → CPhase

def extend (p : Params) : CParams := (p.1,cpx p.2)

@[fun_prop] theorem continuous_extend : Continuous extend := by unfold extend; fun_prop

def translate (k : Mode) (w : InputSpace) : InputSpace := (w.1,w.2 + turn k)

def Invariant (F : System) : Prop :=
  ∀ k x y, F (translate k x, y) = F (x,y)

def Compatible (F : System) : Prop :=
  ∀ (p : Params) (z y : CPhase),
    F ((extend p,star z),star y) = star (F ((extend p,z),y))

variable {F : System} {d : CPhase} {x : InputSpace} {r s ε : ℝ} {a : Params}

theorem branch_congr {E : Type} {F : E × CPhase → CPhase}
    {x x' : E} (h : ∀ y, F (x',y) = F (x,y)) (d : CPhase) (r : ℝ) :
    branch F d r x' = branch F d r x := by
  classical
  by_cases he : ∃ y ∈ ball d r, F (x,y) = 0
  · have he' : ∃ y ∈ ball d r, F (x',y) = 0 := by simpa only [h] using he
    rw [branch,branch,dite_eq_left he',dite_eq_left he]
    have hc : (fun y => y ∈ ball d r ∧ F (x',y) = 0) = (fun y => y ∈ ball d r ∧ F (x,y) = 0) :=
      funext fun y => by rw [h]
    have hh {P Q : CPhase → Prop} (e : P = Q) (hp : ∃ y, P y) (hq : ∃ y, Q y) :
        hp.choose = hq.choose := by subst Q; rfl
    exact hh hc he' he
  · have he' : ¬ ∃ y ∈ ball d r, F (x',y) = 0 := by simpa only [h] using he
    rw [branch,branch,dite_eq_right he',dite_eq_right he]

theorem Invariant.period (h : Invariant F) (k : Mode) (d : CPhase) (r : ℝ) (x : InputSpace) :
    branch F d r (translate k x) = branch F d r x := branch_congr (h k x) d r

theorem Invariant.pull (h : Invariant F) (k : Mode) (hp : Patch F d r (translate k x)) :
    Patch F d r x := by
  refine ⟨?_,?_,?_,?_⟩
  · have ht : AnalyticAt ℂ (translate k) x := (show ContDiffAt ℂ ω (translate k) x by unfold translate; fun_prop).analyticAt
    have he : branch F d r ∘ translate k = branch F d r := funext (h.period k d r)
    rw [← he]
    exact hp.analytic.comp ht
  · rw [← h.period k]
    exact hp.near
  · have he := hp.root
    rwa [h k _, h.period k] at he
  · intro y hy z hz h₁ h₂
    exact hp.unique y hy z hz ((h k x y).trans h₁) ((h k x z).trans h₂)

theorem uniform_patch (hF : Invariant F) (s : ℝ) (he : 0 < ε)
    (hsim : ∀ z : CPhase, Simple F (extend a,z) d) :
    ∃ r, 0 < r ∧ r < ε ∧ ∀ᶠ p in 𝓝 a, ∀ z ∈ Strip s, Patch F d r (extend p,z) := by
  let K := ({extend a} : Set CParams) ×ˢ fundamentalStrip 2 s
  have hK : IsCompact K := isCompact_singleton.prod (isCompact_fundamentalStrip 2 s)
  have hh : ∀ y ∈ K, Simple F y d := by
    rintro ⟨q,z⟩ ⟨hq,_⟩
    rw [mem_singleton_iff] at hq
    change q = extend a at hq
    subst q
    exact hsim z
  obtain ⟨R,hR,hu⟩ := uniform_unique hK hh
  let r := min R (ε/2)
  have hr : 0 < r := lt_min hR (half_pos he)
  have hsub : ball d r ⊆ ball d R := ball_subset_ball (min_le_left _ _)
  have hp : ∀ᶠ p in 𝓝 a, ∀ z ∈ fundamentalStrip 2 s, Patch F d r (extend p,z) := by
    apply (isCompact_fundamentalStrip _ _).eventually_forall_of_forall_eventually
    intro z hz
    have ht : ContinuousAt (fun w : Params × CPhase => (extend w.1,w.2)) (a,z) := by fun_prop
    apply ht.tendsto.eventually
    apply (hsim z).patch hr
    filter_upwards [hu (extend a,z) ⟨rfl,hz⟩] with y hy
    exact fun b hb c hc => hy b (hsub hb) c (hsub hc)
  refine ⟨r,hr,(min_le_right _ _).trans_lt (half_lt_self he),?_⟩
  filter_upwards [hp] with p h
  intro z hz
  obtain ⟨k,hk⟩ := in_box hz
  exact hF.pull k (h _ hk)

end K3HermanRings.Graph
end
