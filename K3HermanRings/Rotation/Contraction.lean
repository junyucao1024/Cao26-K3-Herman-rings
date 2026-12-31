module

public import K3HermanRings.Rotation.Fields
import Mathlib.Tactic

/-!
# Evaluation of the holomorphic volume form on the two generators

The derivative of the transition map acts on both columns. Its
determinant is precisely the factor in the pullback of the form.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Rotation

open Filter Set Projective Geometry Penteract Residue Model
open scoped Topology

theorem det_map (L : EndV) (x y : Vec) : det (L x) (L y) = L.det * det x y := by
  have h (x : Vec) : L x = x 0 • L (basis 0) + x 1 • L (basis 1) := by
    rw [← map_smul,← map_smul,← map_add,← Cover.expand_basis]
  rw [h x,h y,det_two]
  simp only [det,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem analytic_wedge {f g : CPhase → Vec} {x : CPhase}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun z => det (f z) (g z)) x := by
  have hd : Differentiable ℂ (fun p : Vec × Vec => det p.1 p.2) := by unfold det; fun_prop
  exact (hd.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ _ (mem_univ _)).comp
    (hf.prod hg)

namespace Action

variable {s : Param} {U : Set (Surface s)} {V W : Set CPhase}
  {j k : CPhase → Surface s} {z w : CPhase} (A : Action U)

def eval (V : Set CPhase) (j : CPhase → Surface s) (z : CPhase) :=
  omega j z * det (A.field (basis 0) V j z) (A.field (basis 1) V j z)

theorem eval_change (h : Good s) (hj : Chart V j) (hk : Chart W k)
    (hz : z ∈ V) (hw : w ∈ W) (he : k w = j z) (hp : k w ∈ U) :
    A.eval V j z = A.eval W k w := by
  have hv : k w ∈ j '' V := ⟨z,hz,he.symm⟩
  have ha := (hj.coord_reads hv).hol (hk.analytic _ hw)
  have he' : (coord V j ∘ k) w = z := by rw [Function.comp_apply,he,hj.coord_apply hz]
  have hg : k =ᶠ[𝓝 w] j ∘ (coord V j ∘ k) :=
    ((hk.analytic _ hw).cont.tendsto.eventually (hj.open_image.eventually_mem hv)).mono
      fun _ hv => (coord_spec hv).symm
  rw [eval,eval,A.change _ hj hk hz hw he hp,A.change _ hj hk hz hw he hp,det_map,
    pullback h (hj.analytic _ hz) (hk.analytic _ hw) ha he' hg,mul_assoc]

def Contracts (H : Surface s → ℂ) : Prop :=
  ∀ ⦃V j⦄, Chart V j → ∀ ⦃z⦄, z ∈ V → j z ∈ U → H (j z) = A.eval V j z

theorem contraction (h : Good s) : ∃ H, A.Contracts H ∧ AnalyticOnCharts U H := by
  choose D a b hb ha he using atlas h
  let H (p : Surface s) := A.eval (D p) (a p) (b p)
  have hh : A.Contracts H := by
    intro V j hj z hz hp
    exact A.eval_change h (ha _) hj (hb _) hz (he _).symm hp
  refine ⟨H,hh,?_⟩
  intro V j hj z hz hp
  have he' : AnalyticAt ℂ (A.eval V j) z :=
    (analytic h hj hz).mul (analytic_wedge (A.field_analytic _ hj hz hp)
      (A.field_analytic _ hj hz hp))
  apply he'.congr
  filter_upwards [hj.domain.eventually_mem hz,
    (hj.analytic _ hz).cont.tendsto.eventually (A.domain.eventually_mem hp)] with v hv hu
  exact (hh hj hv hu).symm

end Action
end K3HermanRings.Rotation
end
