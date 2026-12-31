module

public import K3HermanRings.Green.Parts
import Mathlib.Tactic

/-! # Symmetry of the local second derivative pairing -/

@[expose] public noncomputable section

namespace K3HermanRings.Green

open Projective Geometry Model Penteract Deck Intersection Pencil Set Filter Calculus MeasureTheory
  K3HermanRings.Lattice Residue Volume Picard
open scoped Topology Real ContDiff

 

open Complex ComplexConjugate TauCeti

variable {U K : Set CPhase} {a : ℂ → ℝ} {g : Scalar} {F G : Potential}

theorem exchange (ha : ContDiff ℝ 1 a)
    (hK : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U)
    (hg : ∀ x ∈ K, AnalyticAt ℂ g x) (hF : ∀ x ∈ K, ContDiffAt ℝ 2 F x)
    (hG : ∀ x ∈ K, ContDiffAt ℝ 2 G x) (hz : ∀ x ∈ U \ K, F x = 0) :
    (∫ x in K, G x * (a (g x) * leaf F g x)) =
      ∫ x in K, F x * (a (g x) * leaf G g x) := by
  have h₁ := parts ha hK ho hs hg hF hG (by
    intro x hx
    have he : (fun z => (F z : ℂ)) =ᶠ[𝓝 x] (fun _ => 0) :=
      ((ho.sdiff hK.isClosed).eventually_mem hx).mono fun _ hy => by simp [hz _ hy]
    simp [along,dz,he.wirtingerDeriv_eq])
  have h₂ := parts ha hK ho hs hg hG hF (fun x hx => by simp [hz _ hx])
  have hc := congrArg (starRingEnd ℂ) h₂
  rw [conj_ofReal,map_neg,← integral_conj] at hc
  apply Complex.ofReal_injective
  rw [h₁,hc]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x => by simp [cross,mul_comm])

def linearCoord (v z : CPhase) : ℂ := z 1 * v 0 - z 0 * v 1

theorem linear_hol (v x : CPhase) : AnalyticAt ℂ (linearCoord v) x := by
  have hd : Differentiable ℂ (linearCoord v) := by unfold linearCoord; fun_prop
  exact hd.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ _ (mem_univ _)

theorem ham_linear (v x : CPhase) : ham (linearCoord v) x = v := by
  let L : CPhase →L[ℂ] ℂ :=
    v 0 • ContinuousLinearMap.proj 1 - v 1 • ContinuousLinearMap.proj 0
  have he : linearCoord v = ⇑L := funext fun z => by simp [linearCoord,L,mul_comm]
  simp only [he,ham,d,L.fderiv]
  funext i
  fin_cases i <;> simp [L,Calculus.e]

theorem compact_exchange (v : CPhase)
    (hK : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U)
    (hF : ∀ x ∈ K, ContDiffAt ℝ 2 F x)
    (hG : ∀ x ∈ K, ContDiffAt ℝ 2 G x) (hz : ∀ x ∈ U \ K, F x = 0) :
    (∫ x in K, G x * lap F x v) = ∫ x in K, F x * lap G x v := by
  simpa only [one_mul,leaf,ham_linear] using exchange (a := fun _ => 1)
    contDiff_const hK ho hs (fun x _ => linear_hol v x) hF hG hz

end K3HermanRings.Green
end
