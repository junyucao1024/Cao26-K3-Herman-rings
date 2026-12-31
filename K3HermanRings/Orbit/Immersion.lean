module

public import K3HermanRings.Orbit.Coordinates
import Mathlib.Tactic

/-! # Averaging over all minors includes the regular directions at branch points -/

@[expose] public noncomputable section

namespace K3HermanRings.Orbit

open Projective Intersection Metric Set Filter K3HermanRings.Lattice Penteract Calculus
open scoped Topology

variable {s : Param} {j : CPhase → Surface s} {U : Set CPhase} {x : CPhase} {d : Choice}

theorem immersion (h : Good s) (hj : Chart U j) (hx : x ∈ U) (hp : Fit d (j x))
    (v : CPhase) (hv : ∀ i, fderiv ℂ ((H s i).localFun j (d i)) x v = 0) : v = 0 := by
  obtain ⟨Q,hQ,_,_,hq⟩ := hj.inverse_germ hx
  obtain ⟨g,hg,he⟩ := hQ hp.rep
  let F := read d ∘ j
  let L := ContinuousLinearMap.pi (fun i => fderiv ℂ ((H s i).localFun j (d i)) x)
  have hf : HasFDerivAt F L x :=
    hasFDerivAt_pi.mpr fun i => ((H s i).hol (hj.analytic _ hx) (hp i)).differentiableAt.hasFDerivAt
  have ht : AnalyticAt ℂ (g ∘ lift d) (F x) := hg.comp (lift_hol d _)
  have hh : (g ∘ lift d) ∘ F =ᶠ[𝓝 x] id := by
    filter_upwards [((lift_hol d _).continuousAt.comp hf.continuousAt).tendsto.eventually he,
      hq,(hj.analytic _ hx).cont.tendsto.eventually (hp.event h)] with w hw hw' hm
    exact (hw _ hm.rep).trans hw'
  have hd := hh.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp x ht.differentiableAt hf.differentiableAt,hf.fderiv,fderiv_id] at hd
  have hl : L v = 0 := funext hv
  have hh' := DFunLike.congr_fun hd v
  rw [ContinuousLinearMap.comp_apply,hl,map_zero,ContinuousLinearMap.id_apply] at hh'
  exact hh'.symm

theorem minor (h : Good s) (hj : Chart U j) (hx : x ∈ U) (hp : Fit d (j x)) :
    ∃ i l, jac ((H s i).localFun j (d i)) ((H s l).localFun j (d l)) x ≠ 0 := by
  by_contra! he
  have hh (l) : ham ((H s l).localFun j (d l)) x = 0 :=
    immersion h hj hx hp _ fun i => he i l
  have hn : e 0 = 0 := by
    apply immersion h hj hx hp
    intro i
    have hi := congrFun (hh i) 1
    simp [ham,e,Calculus.d] at hi
    exact hi
  simpa [e] using congrFun hn 0

variable {ι : Type} (P : ι → Pencil s) (b : ι → Digit) (p : Surface s)

def centered (j : CPhase → Surface s) (i : ι) := fun y =>
  (P i).localFun j (b i) y - affine (b i) (P i p)

theorem centered_zero (j : CPhase → Surface s) (x : CPhase) (i) :
    centered P b (j x) j i x = 0 := sub_self _

theorem centered_hol (hj : HolAt j x) {i : ι} (hp : (P i (j x)).rep (b i) ≠ 0) :
    AnalyticAt ℂ (centered P b p j i) x :=
  ((P i).hol hj hp).sub analyticAt_const

theorem centered_jac (j : CPhase → Surface s) (i l : ι) (x : CPhase) :
    jac (centered P b p j i) (centered P b p j l) x =
      jac ((P i).localFun j (b i)) ((P l).localFun j (b l)) x := by
  unfold centered
  simp only [jac,ham,Calculus.d,fderiv_sub_const]

theorem graph_minor (h : Good s) (hj : Chart U j) (hx : x ∈ U)
    {n : ℕ} (hn : 0 < n) {c : Fin n × Ax → Digit}
    (hc : ∀ i, (graphPencils h n i (j x)).rep (c i) ≠ 0) :
    ∃ i l, jac (centered (graphPencils h n) c (j x) j i)
      (centered (graphPencils h n) c (j x) j l) x ≠ 0 := by
  let zero : Fin n := ⟨0,hn⟩
  have hg (i) : graphPencils h n (zero,i) = H s i := by simp [graphPencils,zero]
  have hp : Fit (fun i => c (zero,i)) (j x) := fun i => by
    rw [← hg i]
    exact hc _
  obtain ⟨i,l,hil⟩ := minor h hj hx hp
  refine ⟨(zero,i),(zero,l),?_⟩
  rw [centered_jac,hg,hg]
  exact hil

end K3HermanRings.Orbit
end
