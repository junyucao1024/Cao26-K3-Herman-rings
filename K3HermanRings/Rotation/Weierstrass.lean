module

public import K3HermanRings.Residue.Forms
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-!
# Locally uniform limits in the bidisc

Apply the one-variable Weierstrass theorem on every complex line
and then Osgood's lemma. Differentiating on lines also gives
convergence in the operator norm in dimension two.
-/

public noncomputable section

namespace K3HermanRings.Rotation

open Filter Set Function Geometry Model Residue
open scoped Topology

variable {ι : Type} {l : Filter ι}

theorem jointly_uniform {X Y : Type} [TopologicalSpace X] [UniformSpace Y]
    {F : ι → X → Y} {f : X → Y} {V : Set X} (ho : IsOpen V)
    (hc : ∀ x ∈ V, ContinuousAt f x)
    (h : ∀ x ∈ V, Tendsto (uncurry F) (l ×ˢ 𝓝 x) (𝓝 (f x))) :
    TendstoLocallyUniformlyOn F f l V := by
  rw [ho.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  exact fun x hx => (((hc x hx).tendsto.comp tendsto_snd).prodMk_nhds
    (h x hx)).mono_right (nhds_le_uniformity _)

theorem end_tendsto {G : ι → EndV} {A : EndV}
    (h : ∀ v, Tendsto (fun i => G i v) l (𝓝 (A v))) : Tendsto G l (𝓝 A) := by
  let e (i : Digit) (v : Vec) : EndV :=
    (ContinuousLinearMap.proj i : Vec →L[ℂ] ℂ).smulRight v
  have hc (i : Digit) : Continuous (e i) := by unfold e; fun_prop
  have he (M : EndV) : e 0 (M (basis 0)) + e 1 (M (basis 1)) = M := by
    apply ContinuousLinearMap.ext
    intro z
    change z 0 • M (basis 0) + z 1 • M (basis 1) = M z
    rw [← map_smul,← map_smul,← map_add,← Cover.expand_basis]
  have ht := (((hc 0).tendsto _).comp (h (basis 0))).add (((hc 1).tendsto _).comp (h (basis 1)))
  simpa only [Function.comp_def,he] using ht

variable {F : ι → CPhase → CPhase} {f : CPhase → CPhase} {V : Set CPhase} {x : CPhase}

theorem slice (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) V)
    (x v : CPhase) : ∀ᶠ i in l, DifferentiableOn ℂ
      (fun z : ℂ => F i (x + z • v)) {z : ℂ | x + z • v ∈ V} := by
  filter_upwards [hF] with i hi
  exact hi.comp (show Differentiable ℂ (fun z : ℂ => x + z • v) by fun_prop).differentiableOn
    (fun _ h => h)

theorem limit_analytic [l.NeBot] (ho : IsOpen V) (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) V)
    (ht : TendstoLocallyUniformlyOn F f l V) (hx : x ∈ V) : AnalyticAt ℂ f x := by
  have hc := ht.continuousOn (hF.frequently.mono fun _ h => h.continuousOn)
  apply hc.analyticAt_of_lineDifferentiableAt (ho.mem_nhds hx)
  intro y hy v
  have h : Continuous (fun z : ℂ => y + z • v) := by fun_prop
  have ht' := ht.comp _ (mapsTo_preimage (fun z : ℂ => y + z • v) V) h.continuousOn
  have ho' := ho.preimage h
  exact (ht'.differentiableOn (slice hF y v) ho').differentiableAt
    (ho'.mem_nhds (by simpa using hy))

theorem limit_derivative [l.NeBot] (ho : IsOpen V) (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) V)
    (ht : TendstoLocallyUniformlyOn F f l V) (hx : x ∈ V) :
    Tendsto (fun i => fderiv ℂ (F i) x) l (𝓝 (fderiv ℂ f x)) := by
  apply end_tendsto
  intro v
  have h : Continuous (fun z : ℂ => x + z • v) := by fun_prop
  have ht' := ht.comp _ (mapsTo_preimage (fun z : ℂ => x + z • v) V) h.continuousOn
  have hd := (ht'.deriv (slice hF x v) (ho.preimage h)).tendsto_at
    (a := 0) (by simpa using hx)
  rw [← (limit_analytic ho hF ht hx).differentiableAt.lineDeriv_eq_fderiv]
  apply hd.congr'
  filter_upwards [hF] with i hi
  exact (hi.differentiableAt (ho.mem_nhds hx)).lineDeriv_eq_fderiv

end K3HermanRings.Rotation
end
