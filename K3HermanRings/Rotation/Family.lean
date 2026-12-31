module

public import K3HermanRings.Rotation.Weierstrass
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic

/-!
# Continuous families of holomorphic maps

For a moving center z and a fixed vector v, restrict each map to
the complex line through z in direction v. Joint continuity implies
locally uniform convergence on a fixed small disc along these lines.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Rotation

open Set Filter Function Residue
open scoped Topology

abbrev Family := ℝ → CPhase → CPhase

structure LocalFlow (F : Family) (I : Set ℝ) (W : Set CPhase) : Prop where
  time : IsOpen I
  space : IsOpen W
  zero : (0 : ℝ) ∈ I
  identity : ∀ z ∈ W, F 0 z = z
  add : ∀ t ∈ I, ∀ z ∈ W, ∀ s, F s (F t z) = F (s+t) z
  joint : ∀ t ∈ I, ∀ z ∈ W, ContinuousAt (uncurry F) (t,z)
  hol : ∀ t ∈ I, ∀ z ∈ W, AnalyticAt ℂ (F t) z

namespace LocalFlow

variable {F : Family} {I : Set ℝ} {W : Set CPhase}
  {t : ℝ} {z : CPhase} (h : LocalFlow F I W)

include h

theorem curve (ht : t ∈ I) (hz : z ∈ W) : ContinuousAt (fun u => F u z) t :=
  (h.joint _ ht _ hz).comp (f := fun u => (u,z)) (continuousAt_id.prodMk_nhds continuousAt_const)

theorem slice_deriv (ht : t ∈ I) (hz : z ∈ W) (v : CPhase) :
    ContinuousAt (fun p : ℝ × CPhase => fderiv ℂ (F p.1) p.2 v) (t,z) := by
  let L := fun (w : CPhase) (s : ℂ) => w + s • v
  have hc : Continuous (fun p : CPhase × ℂ => L p.1 p.2) := by unfold L; fun_prop
  have h₀ : L z 0 ∈ W := by simpa [L]
  have hn := (hc.tendsto (z,0)).eventually (h.space.eventually_mem h₀)
  rw [nhds_prod_eq,eventually_prod_iff] at hn
  obtain ⟨P,hP,Q,hQ,hpq⟩ := hn
  obtain ⟨D,hd,ho,hz'⟩ := eventually_nhds_iff.mp hQ
  let G (p : ℝ × CPhase) (s : ℂ) := F p.1 (L p.2 s)
  have hmem (s : ℂ) (hs : s ∈ D) : L z s ∈ W := hpq hP.self_of_nhds (hd _ hs)
  have hlim : TendstoLocallyUniformlyOn G (G (t,z)) (𝓝 (t,z)) D := by
    apply jointly_uniform ho
    · intro s hs
      exact (h.hol _ ht _ (hmem s hs)).continuousAt.comp
        (f := L z) (by unfold L; fun_prop)
    · intro s hs
      rw [← nhds_prod_eq]
      exact (h.joint _ ht _ (hmem s hs)).tendsto.comp
        (show ContinuousAt (fun p : (ℝ × CPhase) × ℂ => (p.1.1,L p.1.2 p.2)) ((t,z),s) by
          unfold L; fun_prop).tendsto
  have hdiff : ∀ᶠ p in 𝓝 (t,z), DifferentiableOn ℂ (G p) D := by
    filter_upwards [continuousAt_fst.tendsto.eventually (h.time.eventually_mem ht),
      continuousAt_snd.tendsto.eventually hP] with p hp hp'
    intro s hs
    exact (((h.hol _ hp _ (hpq hp' (hd _ hs))).differentiableAt).comp s
      (f := L p.2) (by unfold L; fun_prop)).differentiableWithinAt
  have he (p : ℝ × CPhase) (hp : p.1 ∈ I) (hp' : p.2 ∈ W) :
      deriv (G p) 0 = fderiv ℂ (F p.1) p.2 v :=
    (h.hol _ hp _ hp').differentiableAt.lineDeriv_eq_fderiv
  have hh := (hlim.deriv hdiff ho).tendsto_at hz'
  rw [he _ ht hz] at hh
  apply hh.congr'
  filter_upwards [continuousAt_fst.tendsto.eventually (h.time.eventually_mem ht),
    continuousAt_snd.tendsto.eventually (h.space.eventually_mem hz)] with p hp hp'
  exact he p hp hp'

theorem spatial (ht : t ∈ I) (hz : z ∈ W) :
    ContinuousAt (fun p : ℝ × CPhase => fderiv ℂ (F p.1) p.2) (t,z) :=
  end_tendsto fun v => h.slice_deriv ht hz v

theorem initial (hz : z ∈ W) : fderiv ℂ (F 0) z = ContinuousLinearMap.id ℂ CPhase :=
  (show F 0 =ᶠ[𝓝 z] id from (h.space.eventually_mem hz).mono fun w hw => h.identity w hw).fderiv_eq.trans
    (fderiv_id (𝕜 := ℂ))

end LocalFlow
end K3HermanRings.Rotation
end
