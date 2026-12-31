module

public import K3HermanRings.Central.Exchange
import Mathlib.Tactic

/-! # Complex angle charts through every real point of the singular fiber -/

@[expose] public noncomputable section

namespace K3HermanRings.Central

open Projective Model Penteract Graph Set Filter Metric
open scoped Topology Real



def angularLift (p : CPhase × CPhase) : Lift :=
  (fun i => ![lines p.2 i 0 - p.1 i * lines p.2 i 1,
    lines p.2 i 1 + p.1 i * lines p.2 i 0],lines p.2)

theorem analytic_lift : AnalyticOnNhd ℂ angularLift univ := by
  apply DifferentiableOn.analyticOnNhd_of_finiteDimensional _ isOpen_univ
  apply Differentiable.differentiableOn
  refine Differentiable.prodMk ?_ (lines_diff.comp differentiable_snd)
  apply differentiable_pi.mpr
  intro i
  apply differentiable_pi.mpr
  intro j
  fin_cases j <;> simp <;> fun_prop

variable {t : Phase} (b : Bool) (z : CPhase)

def sheet (t : Phase) (b : Bool) (z : CPhase) := sectionY t b (dirs z)

theorem represents (t : Phase) :
    Represents (angularLift (cpx (offset t b),z)) (sheet t b z) :=
  ⟨lift_valid _ (lines_valid _),lines_valid _,Prod.ext (rotate_proj _ (lines_valid z)).symm rfl⟩

theorem hol (t : Phase) : HolAt (sheet t b) z := by
  refine ⟨fun w => angularLift (cpx (offset t b),w),?_,Eventually.of_forall fun _ => represents _ _ _⟩
  exact (analytic_lift _ (mem_univ _)).comp (f := fun w => (cpx (offset t b),w))
    (analyticAt_const.prod analyticAt_id)

theorem small_inj : InjOn dirs (ball z (1/2)) := by
  intro x hx y hy he
  have hd : dist x y < 1 := by
    linarith [dist_triangle x z y,mem_ball.mp hx,mem_ball.mp hy,dist_comm z y]
  obtain ⟨k,rfl⟩ := (wind_eq _ _).mp ((dirs_eq _ _).mp he)
  rw [dist_eq_norm,add_sub_cancel_left] at hd
  funext i
  have hh := (norm_le_pi_norm (turn k) i).trans_lt hd
  have hi : |k i| < (1:ℤ) := by
    simp only [turn,Complex.norm_intCast] at hh
    exact_mod_cast hh
  have : k i = 0 := by rw [abs_lt] at hi; omega
  simp [turn,this]

theorem inverse_near (ht : ∀ i, t i ≠ 0) :
    ∀ᶠ p in 𝓝 (sheet t b z), sectionY t b p.val.2 = p := by
  let other := fun p : Surface (central t) => sectionY t (!b) p.val.2
  have ho : Continuous other := (sectionY_cont _ _).comp continuous_subtypeVal.snd
  have hp : other (sheet t b z) ≠ sheet t b z := by
    cases b
    · exact (y_distinct (free_dirs ht z)).symm
    exact y_distinct (free_dirs ht z)
  have hf : Tendsto (fun p : Surface (central t) => p.val.2) (𝓝 (sheet t b z)) (𝓝 (dirs z)) :=
    continuous_subtypeVal.snd.tendsto _
  filter_upwards [(isOpen_ne_fun ho continuous_id).eventually_mem hp,
    hf.eventually ((free_open t).eventually_mem (free_dirs ht z))] with p hn hq
  obtain ⟨c,hc⟩ := y_split p hq
  rcases show c = b ∨ c = !b by cases c <;> cases b <;> decide with rfl|rfl
  · exact hc
  exact (hn hc).elim

theorem analytic_chart (ht : ∀ i, t i ≠ 0) : Chart (ball z (1/2)) (sheet t b) := by
  refine ⟨isOpen_ball,fun _ hx _ hy he => small_inj z hx hy
    (congrArg (fun p => p.val.2) he),fun _ _ => hol _ _ _,?_⟩
  intro u _
  let F := fun p : Surface (central t) => arc u p.val.2
  refine ⟨F,?_,arc_self u,?_⟩
  · intro x hx
    have hp : proj x.2 = dirs u := congrArg Prod.snd hx.eq
    refine ⟨fun y => arc u (proj y.2),(arc_proj_analytic hx.second hp).comp
      (f := Prod.snd) analyticAt_snd,?_⟩
    exact Eventually.of_forall fun _ _ hy => congrArg (arc u) (congrArg Prod.snd hy.eq)
  have hu : Tendsto (fun p : Surface (central t) => p.val.2) (𝓝 (sheet t b u)) (𝓝 (dirs u)) :=
    continuous_subtypeVal.snd.tendsto _
  filter_upwards [hu.eventually (dirs_arc u),inverse_near b u ht] with p hp he
  exact (congrArg (sectionY t b) hp).trans he

end K3HermanRings.Central
end
