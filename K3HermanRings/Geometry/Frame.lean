module

public import K3HermanRings.Geometry.Rank
import Mathlib.Tactic

/-! # Oriented affine frames on the product of projective lines -/

@[expose] public noncomputable section

namespace K3HermanRings.Geometry

open Filter Projective Cover Set
open scoped Topology

abbrev Four := CPhase × CPhase

structure PairFrame where
  x : VPair
  m : VPair
  good : Transverse x m

namespace PairFrame

variable (F : PairFrame)

def wt : ℂ := det (F.x 0) (F.m 0) * det (F.x 1) (F.m 1)

theorem wt_ne : F.wt ≠ 0 := mul_ne_zero (F.good 0) (F.good 1)

def lift (t : Vec) : VPair := fun i => F.x i + t i • F.m i

@[simp] theorem lift_zero : F.lift 0 = F.x := by ext i j; simp [lift]

theorem trans (t : Vec) : Transverse (F.lift t) F.m :=
  fun i => by simpa [lift,det_add_left,det_smul_left] using F.good i

theorem valid (t : Vec) : Valid (F.lift t) :=
  fun i he => F.trans t i (by rw [he,det_zero_left])

def arg (v : VPair) : Vec := fun i => det (F.x i) (v i) / det (v i) (F.m i)

def read (p : PPair) : Vec := F.arg (rep p)

def sees (p : PPair) : Prop := Transverse (rep p) F.m

theorem arg_lift (t : Vec) : F.arg (F.lift t) = t := by
  funext i
  simp [arg,lift,det_add_right,det_add_left,det_smul_left,det_smul_right,F.good i]

theorem read_proj {v : VPair} (hv : Valid v) : F.read (proj v) = F.arg v := by
  obtain ⟨a,ha,he⟩ := scale_rep hv rfl
  funext i
  simp only [read,he,arg,det_smul_left,det_smul_right,mul_div_mul_left _ _ (ha i)]

theorem sees_proj {v : VPair} (hv : Valid v) :
    F.sees (proj v) ↔ Transverse v F.m := by
  obtain ⟨a,ha,he⟩ := scale_rep hv rfl
  simp [sees,he,Transverse,det_smul_left,ha]

theorem scale {v : VPair} (hv : Transverse v F.m) (i : Digit) :
    F.lift (F.arg v) i = (det (F.x i) (F.m i) / det (v i) (F.m i)) • v i := by
  apply (smul_right_injective Vec (hv i))
  dsimp only
  rw [lift,arg,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ (hv i),
    mul_div_cancel₀ _ (hv i),← det_formula]

theorem proj_read {p : PPair} (h : F.sees p) : proj (F.lift (F.read p)) = p := by
  funext i
  rw [proj,read,F.scale h,point_smul (div_ne_zero (F.good i) (h i)) (valid_rep _ _)]
  exact point_rep _

theorem analytic {v : VPair} (hv : Transverse v F.m) : AnalyticAt ℂ F.arg v := by
  apply AnalyticAt.pi (f := fun i (u : VPair) => det (F.x i) (u i) / det (u i) (F.m i))
  intro i
  have h₁ : Differentiable ℂ (fun u : VPair => det (F.x i) (u i)) := by unfold det; fun_prop
  have h₂ : Differentiable ℂ (fun u : VPair => det (u i) (F.m i)) := by unfold det; fun_prop
  exact (h₁.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ _ (mem_univ _)).div
    (h₂.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ _ (mem_univ _)) (hv i)

theorem event {v : VPair} (hv : Transverse v F.m) :
    ∀ᶠ u in 𝓝 v, Transverse u F.m :=
  eventually_all.mpr fun i => (continuous_det (continuous_apply i) continuous_const).continuousAt.eventually_ne
    (hv i)

theorem neighborhood {p : PPair} (hp : F.sees p) : ∀ᶠ q in 𝓝 p, F.sees q := by
  obtain ⟨g,hg,he⟩ := local_lift p
  have ht := (F.sees_proj he.self_of_nhds.1).mp (by rwa [he.self_of_nhds.2])
  filter_upwards [he,hg.tendsto.eventually (F.event ht)] with q hq h'
  exact hq.2 ▸ (F.sees_proj hq.1).mpr h'

@[fun_prop] theorem lift_diff : Differentiable ℂ F.lift := by unfold lift; fun_prop

end PairFrame

structure Frame where
  one : PairFrame
  two : PairFrame

namespace Frame

variable (F : Frame)

def wt := F.one.wt * F.two.wt
def lift (z : Four) : Lift := (F.one.lift z.1,F.two.lift z.2)
def param (z : Four) : Ambient := project (F.lift z)
def arg (v : Lift) : Four := (F.one.arg v.1,F.two.arg v.2)
def read (p : Ambient) : Four := (F.one.read p.1,F.two.read p.2)
def sees (p : Ambient) := F.one.sees p.1 ∧ F.two.sees p.2
def sectionAt (s : Param) (z : Four) := eqns s (F.one.lift z.1) (F.two.lift z.2)
def readOn {s : Param} (p : Surface s) := F.read p.val

theorem wt_ne : F.wt ≠ 0 := mul_ne_zero F.one.wt_ne F.two.wt_ne

@[simp] theorem read_param (z : Four) : F.read (F.param z) = z := by
  exact Prod.ext ((F.one.read_proj (F.one.valid _)).trans (F.one.arg_lift _))
    ((F.two.read_proj (F.two.valid _)).trans (F.two.arg_lift _))

@[simp] theorem sees_param (z : Four) : F.sees (F.param z) :=
  ⟨(F.one.sees_proj (F.one.valid _)).mpr (F.one.trans _),
    (F.two.sees_proj (F.two.valid _)).mpr (F.two.trans _)⟩

theorem param_read {p : Ambient} (hp : F.sees p) : F.param (F.read p) = p :=
  Prod.ext (F.one.proj_read hp.1) (F.two.proj_read hp.2)

theorem neighborhood {s : Param} {p : Surface s} (hp : F.sees p.val) :
    ∀ᶠ q in 𝓝 p, F.sees q.val :=
  ((continuous_subtypeVal.fst.tendsto p).eventually (F.one.neighborhood hp.1)).and
    ((continuous_subtypeVal.snd.tendsto p).eventually (F.two.neighborhood hp.2))

theorem frame_at (p : Ambient) : ∃ G : Frame, G.param 0 = p := by
  obtain ⟨m,hm⟩ := transversal (valid_rep p.1)
  obtain ⟨n,hn⟩ := transversal (valid_rep p.2)
  refine ⟨⟨⟨_,_,hm⟩,⟨_,_,hn⟩⟩,?_⟩
  simp [param,project,lift]

theorem locus_param (s : Param) (z : Four) :
    F.param z ∈ locus s ↔ F.sectionAt s z = 0 :=
  locus_iff s (F.one.valid _) (F.two.valid _)

theorem zero {s : Param} {p : Surface s} (hp : F.sees p.val) :
    F.sectionAt s (F.readOn p) = 0 :=
  (F.locus_param s _).mp (by rw [readOn,F.param_read hp]; exact p.property)

@[fun_prop] theorem lift_diff : Differentiable ℂ F.lift := by unfold lift; fun_prop

theorem lift_analytic (z : Four) : AnalyticAt ℂ F.lift z :=
  F.lift_diff.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ _ (mem_univ _)

theorem section_diff (s : Param) : Differentiable ℂ (F.sectionAt s) := by
  apply differentiable_pi.mpr
  intro i
  simp only [sectionAt,eqns_formula]
  fun_prop

theorem section_analytic (s : Param) (z : Four) : AnalyticAt ℂ (F.sectionAt s) z :=
  (F.section_diff s).differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ _ (mem_univ _)

variable {s : Param} {p : Surface s} {x : Lift} {j : CPhase → Surface s} {u : CPhase}

theorem read_rep (hx : Represents x p) : F.readOn p = F.arg x := by
  rw [readOn,← hx.eq]
  exact Prod.ext (F.one.read_proj hx.first) (F.two.read_proj hx.second)

theorem arg_analytic (hx : Represents x p) (hp : F.sees p.val) : AnalyticAt ℂ F.arg x := by
  rw [← hx.eq] at hp
  have ht := (F.one.sees_proj hx.first).mp hp.1
  have ht' := (F.two.sees_proj hx.second).mp hp.2
  exact ((F.one.analytic ht).comp analyticAt_fst).prod ((F.two.analytic ht').comp analyticAt_snd)

theorem read_cont (hp : F.sees p.val) : ContinuousAt F.readOn p := by
  obtain ⟨g,hg,he⟩ := local_rep p
  have ha := F.arg_analytic he.self_of_nhds hp
  exact (ha.continuousAt.comp hg).congr_of_eventuallyEq (he.mono fun _ h => F.read_rep h)

theorem read_analytic (hj : HolAt j u) (h : F.sees (j u).val) :
    AnalyticAt ℂ (F.readOn ∘ j) u := by
  obtain ⟨g,hg,he⟩ := hj
  have ha := F.arg_analytic he.self_of_nhds h
  exact (ha.comp hg).congr (he.mono fun _ h => (F.read_rep h).symm)

theorem reads (hp : F.sees p.val) (L : Four →L[ℂ] CPhase) : Reads (L ∘ F.readOn) p := by
  intro x hx
  exact ⟨L ∘ F.arg,(L.analyticAt _).comp (F.arg_analytic hx hp),
    Eventually.of_forall fun _ q hq => congrArg L (F.read_rep hq).symm⟩

end Frame
end K3HermanRings.Geometry
end
