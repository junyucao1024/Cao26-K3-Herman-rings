module

public import K3HermanRings.Residue.Value
import Mathlib.Tactic

/-!
# Adjunction for the two multidegree (1,1,1,1) equations

The residue is holomorphic on every chart and is nowhere zero.
The proof uses the ordinary ambient differential and the inverse germ.
-/

public noncomputable section

namespace K3HermanRings

open Projective Geometry Penteract Filter Set
open scoped Topology

variable {s : Param} {j : CPhase → Surface s} {U : Set CPhase} {u : CPhase}

theorem Projective.Chart.inverse_germ (hj : Chart U j) (hu : u ∈ U) :
    ∃ Q, Reads Q (j u) ∧ Q (j u) = u ∧ (∀ᶠ q in 𝓝 (j u), j (Q q) = q) ∧
      ∀ᶠ v in 𝓝 u, Q (j v) = v := by
  obtain ⟨Q,hQ,he,hq⟩ := hj.inverse u hu
  have hc := (hj.analytic u hu).cont
  refine ⟨Q,hQ,he,hq,?_⟩
  have hn : Tendsto (Q ∘ j) (𝓝 u) (𝓝 u) := by
    simpa only [Function.comp_apply,he] using (hQ.cont.comp hc).tendsto
  filter_upwards [hn.eventually (hj.domain.eventually_mem hu),hc.tendsto.eventually hq,
    hj.domain.eventually_mem hu] with v hv hq' hv'
  exact hj.inj hv hv' hq'

namespace Residue

variable {F : Frame}

theorem represented (hf : F.sees (j u).val) :
    Represents (F.lift (F.readOn (j u))) (j u) :=
  ⟨F.one.valid _,F.two.valid _,F.param_read hf⟩

theorem immersion (hj : Chart U j) (hu : u ∈ U) (hf : F.sees (j u).val) :
    Function.Injective (tangent F j u) := by
  obtain ⟨Q,hQ,_,_,hq⟩ := hj.inverse_germ hu
  obtain ⟨g,hg,he⟩ := hQ (represented hf)
  let f := F.readOn ∘ j
  have ha : AnalyticAt ℂ f u := F.read_analytic (hj.analytic _ hu) hf
  have ht : AnalyticAt ℂ (g ∘ F.lift) (f u) := hg.comp (F.lift_analytic _)
  have hh : (g ∘ F.lift) ∘ f =ᶠ[𝓝 u] id := by
    filter_upwards [((F.lift_analytic _).comp ha).continuousAt.tendsto.eventually he,hq,
      (hj.analytic _ hu).cont.tendsto.eventually (F.neighborhood hf)] with w hw hw' hm
    exact (hw _ (represented hm)).trans hw'
  have hd := hh.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp u ht.differentiableAt ha.differentiableAt,fderiv_id] at hd
  have hi : Function.LeftInverse (fderiv ℂ (g ∘ F.lift) (f u)) (tangent F j u) :=
    fun v => DFunLike.congr_fun hd v
  exact hi.injective

theorem nonvanishing (h : Good s) (hj : Chart U j) (hu : u ∈ U) : omega j u ≠ 0 := by
  obtain ⟨F,hf⟩ := some_frame (j u)
  have ha := hj.analytic u hu
  exact HasValue.ne (F.full_rank h (F.zero hf)) (tangent_kernel ha hf)
    (immersion hj hu hf) F.wt_ne (omega_frame h ha hf)

theorem analytic (h : Good s) (hj : Chart U j) (hu : u ∈ U) : AnalyticAt ℂ (omega j) u := by
  obtain ⟨F,hf⟩ := some_frame (j u)
  obtain ⟨L,hL⟩ := supplement (F.full_rank h (F.zero hf))
  let f := F.readOn ∘ j
  let a := fun v => F.wt * (fderiv ℂ (L ∘ f) v).det
  let b := fun v => (fderiv ℂ (F.augmented s L) (f v)).det
  have ha : AnalyticAt ℂ f u := F.read_analytic (hj.analytic _ hu) hf
  have ha' : AnalyticAt ℂ a u :=
    analyticAt_const.mul ((analytic_det _).comp ((L.analyticAt _).comp ha).fderiv)
  have hb : AnalyticAt ℂ b u :=
    (analytic_det _).comp (((F.augmented_analytic _ _ _).fderiv).comp ha)
  have hn : b u ≠ 0 := by
    dsimp only [b]
    rw [F.derivative]
    exact (regular_iff _).mp hL
  apply (ha'.div hb hn).congr
  filter_upwards [hb.continuousAt.eventually_ne hn,hj.domain.eventually_mem hu,
    (hj.analytic _ hu).cont.tendsto.eventually (F.neighborhood hf)] with v hv hv' hf'
  change a v / b v = omega j v
  rw [div_eq_iff hv]
  have h' := hj.analytic v hv'
  dsimp only [a,b]
  rw [F.derivative,fderiv_comp v L.differentiableAt (F.read_analytic h' hf').differentiableAt,
    L.fderiv]
  exact (formula h h' hf' L).symm

end Residue
end K3HermanRings
end
