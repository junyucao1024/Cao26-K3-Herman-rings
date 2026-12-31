module

public import K3HermanRings.Rotation.CompactOpen
public import K3HermanRings.Rotation.Generator
import Mathlib.Tactic

/-! # Infinitesimal action in holomorphic coordinates -/

@[expose] public noncomputable section

namespace K3HermanRings.Rotation

open Set Filter Projective Function Geometry
open scoped Topology

def time (d : Phase) (t : ℝ) := tor (t • d)

@[simp] theorem time_zero (d : Phase) : time d 0 = 0 := by simp [time]

@[fun_prop] theorem time_cont (d : Phase) : Continuous (time d) := by unfold time; fun_prop

theorem time_add (d : Phase) (t s : ℝ) : time d (t+s) = time d t + time d s := by
  rw [time,add_smul,tor_add]
  rfl

namespace Action

variable {s : Param} {U : Set (Surface s)} {V W : Set CPhase}
  {j k : CPhase → Surface s} {z w : CPhase} (A : Action U) (d : Phase)

def flow (V : Set CPhase) (j : CPhase → Surface s) : Family :=
  fun t => coord V j ∘ (A.g (time d t) ∘ j)

def field (V : Set CPhase) (j : CPhase → Surface s) := generator (A.flow d V j)

theorem orbit {p : Surface s} (hp : p ∈ U) :
    Tendsto (fun t => A.g (time d t) p) (𝓝 0) (𝓝 p) := by
  have ht := ((A.curve (time d 0) hp).tendsto.comp (time_cont d).continuousAt.tendsto)
  simpa only [time_zero,A.neutral hp] using! ht

theorem flow_domain (hj : Chart V j) (hz : z ∈ V) (hp : j z ∈ U) :
    ∃ I D, z ∈ D ∧ LocalFlow (A.flow d V j) I D := by
  let Φ (t : ℝ) (w : CPhase) := A.g (time d t) (j w)
  have hc (t : ℝ) (w : CPhase) (hw : w ∈ V) (hu : j w ∈ U) :
      ContinuousAt (uncurry Φ) (t,w) :=
    (A.joint (time d t) hu).comp (x := (t,w)) (f := fun p : ℝ × CPhase => (time d p.1,j p.2))
      (((time_cont d).continuousAt.comp continuousAt_fst).prodMk_nhds
        ((hj.analytic _ hw).cont.comp continuousAt_snd))
  have h₀ : Φ 0 z ∈ j '' V := by
    simp only [Φ,time_zero,A.neutral hp]
    exact mem_image_of_mem j hz
  have hn := (hc 0 z hz hp).eventually (hj.open_image.eventually_mem h₀)
  rw [nhds_prod_eq,eventually_prod_iff] at hn
  obtain ⟨P,hP,Q,hQ,hpq⟩ := hn
  obtain ⟨I,hi,ho,hi₀⟩ := eventually_nhds_iff.mp hP
  obtain ⟨D,hd,ho',hz'⟩ := eventually_nhds_iff.mp
    (hQ.and ((hj.domain.eventually_mem hz).and
      ((hj.analytic _ hz).cont.tendsto.eventually (A.domain.eventually_mem hp))))
  have hy (t : ℝ) (ht : t ∈ I) (w : CPhase) (hw : w ∈ D) : Φ t w ∈ j '' V :=
    hpq (hi _ ht) (hd _ hw).1
  refine ⟨I,D,hz',ho,ho',hi₀,?_,?_,?_,?_⟩
  · intro w hw
    simp only [flow,Function.comp_apply,time_zero,A.neutral (hd w hw).2.2,hj.coord_apply (hd w hw).2.1]
  · intro t ht w hw b
    change coord V j (A.g (time d b) (j (coord V j (Φ t w)))) = _
    rw [coord_spec (hy _ ht _ hw)]
    unfold Φ
    rw [A.compose _ _ (hd w hw).2.2,← time_add]
    rfl
  · intro t ht w hw
    exact (hj.coord_cont (hy t ht w hw)).comp (f := uncurry Φ) (x := (t,w)) (hc t w (hd w hw).2.1 (hd w hw).2.2)
  · intro t ht w hw
    exact (hj.coord_reads (hy t ht w hw)).hol (A.hol _ hj (hd w hw).2.1 (hd w hw).2.2)

theorem field_deriv (hj : Chart V j) (hz : z ∈ V) (hp : j z ∈ U) :
    HasDerivAt (fun t => coord V j (A.g (time d t) (j z))) (A.field d V j z) 0 := by
  obtain ⟨_,_,hz,h⟩ := A.flow_domain d hj hz hp
  exact h.has_generator hz

theorem field_analytic (hj : Chart V j) (hz : z ∈ V) (hp : j z ∈ U) :
    AnalyticAt ℂ (A.field d V j) z := by
  obtain ⟨_,_,hz,h⟩ := A.flow_domain d hj hz hp
  exact h.generator_analytic hz

theorem change (hj : Chart V j) (hk : Chart W k) (hz : z ∈ V) (hw : w ∈ W)
    (he : k w = j z) (hp : k w ∈ U) :
    A.field d V j z = fderiv ℂ (coord V j ∘ k) w (A.field d W k w) := by
  have hv : k w ∈ j '' V := ⟨z,hz,he.symm⟩
  have hu : j z ∈ U := he ▸ hp
  have ha := (hj.coord_reads hv).hol (hk.analytic _ hw)
  have hd : HasFDerivAt (coord V j ∘ k) (fderiv ℂ (coord V j ∘ k) w)
      (coord W k (A.g (time d 0) (k w))) := by
    rw [time_zero,A.neutral hp,hk.coord_apply hw]
    exact ha.differentiableAt.hasFDerivAt
  apply (A.field_deriv d hj hz hu).unique
  apply ((hd.restrictScalars ℝ).comp_hasDerivAt 0
    (A.field_deriv d hk hw hp)).congr_of_eventuallyEq
  filter_upwards [(A.orbit d hp).eventually (hk.open_image.eventually_mem
    (mem_image_of_mem k hw))] with t ht
  simp only [Function.comp_apply,coord_spec ht]
  rw [he]

end Action

end K3HermanRings.Rotation
end
