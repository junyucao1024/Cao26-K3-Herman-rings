module

public import K3HermanRings.Green.Decomposition
import Mathlib.Tactic

/-! # Integration by parts against a holomorphic pencil -/

@[expose] public noncomputable section

namespace K3HermanRings.Green

open Projective Geometry Model Penteract Deck Intersection Pencil Set Filter Calculus MeasureTheory
  K3HermanRings.Lattice Residue Volume Picard
open scoped Topology Real ContDiff

 

open Complex ComplexConjugate TauCeti

variable {U K : Set CPhase} {a : ℂ → ℝ} {g : Scalar} {F G : Potential}

def cross (a : ℂ → ℝ) (g : Scalar) (F G : Potential) (x : CPhase) :=
  (a (g x) : ℂ) * (along F g x * conj (along G g x))

theorem parts (ha : ContDiff ℝ 1 a)
    (hK : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U)
    (hg : ∀ x ∈ K, AnalyticAt ℂ g x) (hF : ∀ x ∈ K, ContDiffAt ℝ 2 F x)
    (hG : ∀ x ∈ K, ContDiffAt ℝ 2 G x)
    (hz : ∀ x ∈ U \ K, G x * (along F g x) = 0) :
    ((∫ x in K, G x * (a (g x) * leaf F g x) : ℝ) : ℂ) =
      -(∫ x in K, cross a g F G x) := by
  let b (z : ℂ) := (a z : ℂ)
  let c := fun x => (G x : ℂ)
  have hb : ContDiff ℝ 1 b := ofRealCLM.contDiff.comp ha
  have hd (x) (hx : x ∈ K) : ContDiffAt ℝ 1 c x :=
    ofRealCLM.contDiff.contDiffAt.comp x ((hG x hx).of_le (by norm_num))
  have he (x) (hx : x ∈ U \ K) : (b (g x) * c x) * along F g x = 0 := by
    rw [mul_assoc,show c x * along F g x = 0 from hz x hx,mul_zero]
  have ht := integrate_field (f := fun x => b (g x) * c x) hK ho hs hg hF
    (fun x hx => (hb.contDiffAt.comp x ((hg x hx).contDiffAt.restrict_scalars ℝ)).mul
      (hd x hx)) he
  have hca (x) (hx : x ∈ K) : ContinuousAt (fun y => (a (g y) : ℂ)) x :=
    hb.continuous.continuousAt.comp (hg x hx).continuousAt
  have hi : ContinuousOn (fun x => ((G x * (a (g x) * leaf F g x) : ℝ) : ℂ)) K := by
    intro x hx
    have hl : ContinuousAt (leaf F g) x :=
      lap_cont (hF x hx) ((cd_ham (n := 1) (hg x hx)).continuousAt)
    exact (ofRealCLM.continuous.continuousAt.comp
      ((hG x hx).continuousAt.mul
        ((ha.continuous.continuousAt.comp (hg x hx).continuousAt).mul hl))).continuousWithinAt
  have hi' : ContinuousOn (cross a g F G) K := fun x hx =>
    ((hca x hx).mul (((cd_along (hF x hx) (hg x hx)).continuousAt).mul
      (continuous_star.continuousAt.comp ((cd_along (hG x hx) (hg x hx)).continuousAt)))).continuousWithinAt
  rw [← integral_complex_ofReal,eq_neg_iff_add_eq_zero,
    ← integral_add (hi.integrableOn_compact hK) (hi'.integrableOn_compact hK)]
  refine Eq.trans ?_ ht
  apply setIntegral_congr_fun hK.measurableSet
  intro x hx
  dsimp only
  have hc' := (hd x hx).differentiableAt one_ne_zero
  change _ = _ + _ * conjWirtingerDeriv (fun y => (b ∘ g) y * c y) x (ham g x)
  rw [conjWirtingerDeriv_fun_mul (show DifferentiableAt ℝ (b ∘ g) x from
    (hb.differentiable one_ne_zero _).comp x ((hg x hx).differentiableAt.restrictScalars ℝ)) hc',
    conjWirtingerDeriv_comp_eq_comp_fderiv (hb.differentiable one_ne_zero _) (hg x hx).differentiableAt]
  simp [cross,b,c,ham_ker,conjWirtingerDeriv_ofReal_comp_apply,along,dz]
  ring

end K3HermanRings.Green
end
