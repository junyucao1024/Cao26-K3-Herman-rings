module

public import K3HermanRings.Biannulus.Images
public import K3HermanRings.Projective.Holomorphic
import Mathlib.Tactic

/-! # Local logarithms and holomorphicity of the parametrization -/

public noncomputable section

namespace K3HermanRings

open Filter Set Projective
open scoped Topology Real

theorem localLog_analytic (z : CPhase) : AnalyticAt ℂ (localLog z) (wind z) := by
  rw [TauCeti.analyticAt_iff_eventually_differentiableAt_of_finiteDimensional]
  have hh : ∀ᶠ u in 𝓝 (wind z), ∀ i, u i / wind z i ∈ Complex.slitPlane := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun u : CPhase => u i / wind z i) := by fun_prop
    exact (hc.tendsto _).eventually (Complex.isOpen_slitPlane.eventually_mem
      (by rw [div_self (wind_nonvanishing z i)]; exact Complex.one_mem_slitPlane))
  filter_upwards [hh] with u hu
  refine (differentiableAt_const z).add (g := fun v => logarithm (v / wind z)) ?_
  apply differentiableAt_pi.mpr
  intro i
  have hd : DifferentiableAt ℂ (fun v : CPhase => v i / wind z i) u := by fun_prop
  change DifferentiableAt ℂ (fun v : CPhase => Complex.log (v i / wind z i) / (2 * π * Complex.I)) u
  have h := hd.clog (hu i)
  simp only [div_eq_mul_inv] at h ⊢
  exact h.mul_const _

theorem Projective.arc_proj_analytic {x : VPair} {z : CPhase}
    (hx : Valid x) (he : proj x = dirs z) : AnalyticAt ℂ (arc z ∘ proj) x := by
  have hn : ratios (proj x) = wind z := by rw [he,ratios_dirs]
  have hv : Nonvanishing (ratios (proj x)) := by rw [hn]; exact wind_nonvanishing _
  have ha : AnalyticAt ℂ (ratios ∘ proj) x := by
    rw [TauCeti.analyticAt_iff_eventually_differentiableAt_of_finiteDimensional]
    filter_upwards [hx.eventually,(ratios_proj_diff hx hv).continuousAt.tendsto.eventually
      (nonvanishing_nhds hv)] with y hy hn'
    exact ratios_proj_diff hy hn'
  have hd : AnalyticAt ℂ (localLog z) ((ratios ∘ proj) x) := by
    rw [Function.comp_apply,hn]; exact localLog_analytic z
  exact hd.comp ha

theorem lines_analytic (z : CPhase) : AnalyticAt ℂ lines z :=
  lines_diff.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ z (mem_univ _)

theorem wind_analytic (z : CPhase) : AnalyticAt ℂ wind z :=
  wind_diff.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ z (mem_univ _)

namespace Graph.Selected

variable (D : Selected) {z : CPhase}

theorem j₀_hol_wind (hz : z ∈ Strip D.r) : HolAt D.j₀ (wind z) := by
  have hL := localLog_analytic z
  have hx : AnalyticAt ℂ D.x (localLog z (wind z)) := by rw [localLog_self]; exact D.x_analytic z hz
  have hy : AnalyticAt ℂ D.y (localLog z (wind z)) := by rw [localLog_self]; exact D.y_analytic z hz
  let v (u : CPhase) : Lift := (lines (D.x (localLog z u)),lines (D.y (localLog z u)))
  refine ⟨v,((lines_analytic _).comp (hx.comp hL)).prod ((lines_analytic _).comp (hy.comp hL)),?_⟩
  have ht : Tendsto (localLog z) (𝓝 (wind z)) (𝓝 z) := by
    simpa only [localLog_self] using hL.continuousAt.tendsto
  filter_upwards [ht.eventually ((strip_open D.r).eventually_mem hz),
    nonvanishing_nhds (wind_nonvanishing z)] with u hu hn
  refine ⟨lines_valid _,lines_valid _,?_⟩
  have he := D.j₀_val hu
  rw [wind_localLog z hn] at he
  exact he.symm

theorem j₀_hol (u : CPhase) (hu : u ∈ D.domain) : HolAt D.j₀ u := by
  rw [← D.domain_image] at hu
  obtain ⟨z,hz,rfl⟩ := hu
  exact D.j₀_hol_wind hz

theorem x_inverse (hz : z ∈ Strip D.r) :
    ∃ g : CPhase → CPhase, AnalyticAt ℂ g (D.x z) ∧ g (D.x z) = z ∧
      ∀ᶠ w in 𝓝 (D.x z), D.x (g w) = w := by
  obtain ⟨L,hL⟩ := D.solution.local_equiv hz
  change HasStrictFDerivAt D.x (L : End2) z at hL
  exact ⟨hL.localInverse D.x L z,
    (hL.toOpenPartialHomeomorph D.x).analyticAt_symm' hL.mem_toOpenPartialHomeomorph_source
      (D.x_analytic z hz) hL.hasFDerivAt.fderiv,hL.localInverse_apply_image,
      hL.eventually_right_inverse⟩

end Graph.Selected
end K3HermanRings
end
