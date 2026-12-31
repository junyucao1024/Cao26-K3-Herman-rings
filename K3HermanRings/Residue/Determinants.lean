module

public import K3HermanRings.Geometry.Atlas
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Tactic

/-! # Determinants in two and four dimensions -/

@[expose] public noncomputable section

namespace K3HermanRings.Residue

open Projective Geometry Set

abbrev EndV := Vec →L[ℂ] Vec
abbrev EndW := Four →L[ℂ] Four
abbrev Column := Vec →L[ℂ] Four
abbrev π₁ : Row := ContinuousLinearMap.fst ℂ Vec Vec
abbrev π₂ : Row := ContinuousLinearMap.snd ℂ Vec Vec
abbrev ι₁ : Column := ContinuousLinearMap.inl ℂ Vec Vec
abbrev ι₂ : Column := ContinuousLinearMap.inr ℂ Vec Vec

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem det_comp (A B : E →L[ℂ] E) : (A.comp B).det = A.det * B.det :=
  LinearMap.det_comp A.toLinearMap B.toLinearMap

theorem det_id : (ContinuousLinearMap.id ℂ E).det = 1 := LinearMap.det_id

variable [FiniteDimensional ℂ E]

theorem regular_iff (A : E →L[ℂ] E) : A.IsInvertible ↔ A.det ≠ 0 := by
  rw [ContinuousLinearMap.det,Ne,LinearMap.det_eq_zero_iff_ker_ne_bot,not_ne_iff,
    LinearMap.ker_eq_bot]
  exact ⟨fun h => h.injective,fun h => invertible (fun v hv => h (hv.trans (map_zero A).symm))⟩

theorem analytic_det (L : E →L[ℂ] E) :
    AnalyticAt ℂ (fun M : E →L[ℂ] E => M.det) L := by
  let b := Module.finBasis ℂ E
  have h : Differentiable ℂ (fun M : E →L[ℂ] E => M.det) := by
    simp only [ContinuousLinearMap.det,← LinearMap.det_toMatrix b,Matrix.det_apply',
      LinearMap.toMatrix_apply]
    have he (i j) : Differentiable ℂ (fun M : E →L[ℂ] E => b.repr (M.toLinearMap (b j)) i) :=
      (b.coord i).toContinuousLinearMap.differentiable.comp (show Differentiable ℂ
        (fun M : E →L[ℂ] E => M (b j)) by fun_prop)
    fun_prop
  exact h.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ L (mem_univ _)

end

theorem det_two (L : EndV) : L.det = det (L (Model.basis 0)) (L (Model.basis 1)) := by
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix',Matrix.det_fin_two]
  simp only [LinearMap.toMatrix'_apply,ContinuousLinearMap.coe_coe,det,Model.basis]
  ring

theorem det_scalar (c : ℂ) : (c • ContinuousLinearMap.id ℂ Vec).det = c^2 := by
  change LinearMap.det (c • (LinearMap.id : Vec →ₗ[ℂ] Vec)) = _
  rw [LinearMap.det_smul,LinearMap.det_id,Module.finrank_pi,Fintype.card_fin,mul_one]

theorem det_upper (M : EndW) (A D : EndV)
    (h₁ : ∀ v : Vec, (M (v,0)).1 = A v) (h₂ : ∀ v : Vec, (M (v,0)).2 = 0)
    (h₃ : ∀ v : Vec, (M (0,v)).2 = D v) : M.det = A.det * D.det := by
  let b := Module.finBasis ℂ Vec
  have ha : LinearMap.fst ℂ Vec Vec ∘ₗ M.toLinearMap ∘ₗ LinearMap.inl ℂ Vec Vec =
      A.toLinearMap := LinearMap.ext h₁
  have hb : LinearMap.snd ℂ Vec Vec ∘ₗ M.toLinearMap ∘ₗ LinearMap.inl ℂ Vec Vec =
      0 := LinearMap.ext h₂
  have hd : LinearMap.snd ℂ Vec Vec ∘ₗ M.toLinearMap ∘ₗ LinearMap.inr ℂ Vec Vec =
      D.toLinearMap := LinearMap.ext h₃
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix (b.prod b),
    LinearMap.toMatrix_prod_eq_fromBlocks,ha,hb,hd,map_zero,Matrix.det_fromBlocks_zero₂₁,
    LinearMap.det_toMatrix,LinearMap.det_toMatrix]

theorem det_lower (M : EndW) (A D : EndV)
    (h₁ : ∀ v : Vec, (M (v,0)).1 = A v) (h₂ : ∀ v : Vec, (M (0,v)).1 = 0)
    (h₃ : ∀ v : Vec, (M (0,v)).2 = D v) : M.det = A.det * D.det := by
  let b := Module.finBasis ℂ Vec
  have ha : LinearMap.fst ℂ Vec Vec ∘ₗ M.toLinearMap ∘ₗ LinearMap.inl ℂ Vec Vec =
      A.toLinearMap := LinearMap.ext h₁
  have hb : LinearMap.fst ℂ Vec Vec ∘ₗ M.toLinearMap ∘ₗ LinearMap.inr ℂ Vec Vec =
      0 := LinearMap.ext h₂
  have hd : LinearMap.snd ℂ Vec Vec ∘ₗ M.toLinearMap ∘ₗ LinearMap.inr ℂ Vec Vec =
      D.toLinearMap := LinearMap.ext h₃
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix (b.prod b),
    LinearMap.toMatrix_prod_eq_fromBlocks,ha,hb,hd,map_zero,Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix,LinearMap.det_toMatrix]

end K3HermanRings.Residue
end
