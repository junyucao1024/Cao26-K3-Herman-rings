module

public import K3HermanRings.Calculus.Stokes
import Mathlib.Tactic

/-!
# The Levi form along the fibers of a holomorphic function

A test function F contributes the mixed term
∂F(ham g). Differentiating it in the conjugate direction gives the
diagonal Levi form with no derivative of the holomorphic field.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Calculus

open Set MeasureTheory Filter Complex ComplexConjugate TauCeti
open scoped Topology ContDiff

variable {U K : Set CPhase} {x : CPhase} {f g : Scalar} {F : Potential}

def dz (F : Potential) (x v : CPhase) := wirtingerDeriv (fun z => (F z : ℂ)) x v
def along (F : Potential) (g : Scalar) (x : CPhase) := dz F x (ham g x)
def lap (F : Potential) (x v : CPhase) := (leviForm F x v v).re
def leaf (F : Potential) (g : Scalar) (x : CPhase) := lap F x (ham g x)

theorem along_eq (F : Potential) (g : Scalar) (x : CPhase) :
    along F g x = d g 1 x * dz F x (e 0) - d g 0 x * dz F x (e 1) := by
  simp [along,dz,ham]

theorem cd_dz (hF : ContDiffAt ℝ 2 F x) (v : CPhase) :
    ContDiffAt ℝ 1 (fun z => dz F z v) x :=
  (ofRealCLM.contDiff.contDiffAt.comp x hF).wirtingerDeriv_apply (by norm_num) v

theorem cd_along (hF : ContDiffAt ℝ 2 F x) (hg : AnalyticAt ℂ g x) :
    ContDiffAt ℝ 1 (along F g) x := by
  simp_rw [funext (along_eq F g)]
  exact (((cd_d hg 1).restrict_scalars ℝ).mul (cd_dz hF _)).sub
    (((cd_d hg 0).restrict_scalars ℝ).mul (cd_dz hF _))

theorem derivative_along (hF : ContDiffAt ℝ 2 F x) (hg : AnalyticAt ℂ g x)
    (v : CPhase) : conjWirtingerDeriv (along F g) x v = leviForm F x v (ham g x) := by
  have hm (i j) : conjWirtingerDeriv (fun z => d g i z * dz F z (e j)) x v =
      d g i x * leviForm F x v (e j) := by
    have hd := (cd_d (n := 1) hg i).differentiableAt one_ne_zero
    rw [conjWirtingerDeriv_fun_mul (hd.restrictScalars ℝ)
      ((cd_dz hF _).differentiableAt one_ne_zero),hd.conjWirtingerDeriv_eq_zero]
    simp [dz,conjWirtingerDeriv_wirtingerDeriv_eq_leviForm hF]
  have hc (i j) : DifferentiableAt ℝ (fun z => d g i z * dz F z (e j)) x :=
    (((cd_d hg i).restrict_scalars ℝ).mul (cd_dz hF (e j))).differentiableAt one_ne_zero
  rw [funext (along_eq F g),conjWirtingerDeriv_fun_sub (hc 1 0) (hc 0 1)]
  simp [hm,ham]

theorem lap_cast (hF : ContDiffAt ℝ 2 F x) (v : CPhase) :
    (lap F x v : ℂ) = leviForm F x v v := by
  rw [lap,leviForm_apply_self hF]
  simp

theorem integrate_field (hK : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U)
    (hg : ∀ x ∈ K, AnalyticAt ℂ g x) (hF : ∀ x ∈ K, ContDiffAt ℝ 2 F x)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x)
    (hz : ∀ x ∈ U \ K, f x * along F g x = 0) :
    ∫ x in K, f x * (leaf F g x : ℂ) +
      along F g x * conjWirtingerDeriv f x (ham g x) = 0 := by
  refine Eq.trans ?_ (stokes hK ho hs hg (fun x hx =>
    (hf x hx).mul (cd_along (hF x hx) (hg x hx))) hz)
  apply setIntegral_congr_fun hK.measurableSet
  intro x hx
  dsimp only
  rw [conjWirtingerDeriv_fun_mul ((hf x hx).differentiableAt one_ne_zero)
    ((cd_along (hF x hx) (hg x hx)).differentiableAt one_ne_zero)]
  simp [derivative_along (hF x hx) (hg x hx),leaf,lap_cast (hF x hx)]

theorem exact_integral {a : ℂ → ℝ} (ha : ContDiff ℝ 1 a)
    (hK : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U)
    (hg : ∀ x ∈ K, AnalyticAt ℂ g x) (hF : ∀ x ∈ K, ContDiffAt ℝ 2 F x)
    (hz : ∀ x ∈ U \ K, F x = 0) : ∫ x in K, a (g x) * leaf F g x = 0 := by
  let h (z : ℂ) := (a z : ℂ)
  have hd : ContDiff ℝ 1 h := ofRealCLM.contDiff.comp ha
  have he (x) (hx : x ∈ U \ K) : (h ∘ g) x * along F g x = 0 := by
    have hh : (fun z => (F z : ℂ)) =ᶠ[𝓝 x] (fun _ => 0) :=
      ((ho.sdiff hK.isClosed).eventually_mem hx).mono fun _ hy => by simp [hz _ hy]
    simp [along,dz,hh.wirtingerDeriv_eq]
  have hi := integrate_field hK ho hs hg hF (fun x hx =>
    hd.contDiffAt.comp x ((hg x hx).contDiffAt.restrict_scalars ℝ)) he
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_zero]
  refine Eq.trans ?_ hi
  apply setIntegral_congr_fun hK.measurableSet
  intro x hx
  dsimp only
  rw [conjWirtingerDeriv_comp_eq_comp_fderiv (hd.differentiable one_ne_zero _)
    (hg x hx).differentiableAt]
  simp [h,ham_ker]

end K3HermanRings.Calculus
end
