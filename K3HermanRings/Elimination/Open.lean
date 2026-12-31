module

public import K3HermanRings.Elimination.Lifting
import Mathlib.Tactic

/-! # Openness of fiberwise projective emptiness by a matrix determinant -/

@[expose] public noncomputable section

namespace K3HermanRings.Elimination

open Penteract MvPolynomial Set
open scoped Topology Real



theorem determinant {E ι : Type} [AddCommGroup E] [Module ℂ E] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℂ E) (f : ι → V → E) (hf : ∀ i, Affine (f i)) :
    ∃ p : P, ∀ t, eval t p = LinearMap.det (b.constr ℂ (fun i => f i t)) := by
  choose a ha using fun i j => ((hf j).map (b.coord i)).poly
  let M : Matrix ι ι P := Matrix.of a
  refine ⟨M.det,fun t => ?_⟩
  rw [RingHom.map_det,← LinearMap.det_toMatrix b]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply,Module.Basis.constr_basis]
  exact ha i j t

variable {G : Set (V → P)} {s : V}

theorem principal (hg : Allowed G) (hs : EmptyAt G s) :
    ∃ p : P, eval s p ≠ 0 ∧ ∀ t, eval t p ≠ 0 → EmptyAt G t := by
  classical
  obtain ⟨n,hn⟩ := degree hs
  let E := ↥(forms n)
  have : Module.Finite ℂ E := Module.Finite.of_fg (homogeneousSubmodule_fg _ _ _)
  let b := Module.finBasis ℂ E
  choose f hf he hi using fun i => hg.component (b i) (hn _ (b i).property)
  obtain ⟨p,hp⟩ := determinant b f hf
  have hid : b.constr ℂ (fun i => f i s) = LinearMap.id := by
    apply b.ext
    intro i
    rw [Module.Basis.constr_basis,he,LinearMap.id_apply]
  refine ⟨p,by rw [hp,hid,LinearMap.det_id]; exact one_ne_zero,fun t ht => ?_⟩
  rw [hp] at ht
  apply empty_of_degree (n := n)
  intro q hq
  let L : E →ₗ[ℂ] E := b.constr ℂ (fun i => f i t)
  have hu : IsUnit (LinearMap.det L) := isUnit_iff_ne_zero.mpr ht
  obtain ⟨x,hx⟩ := (LinearMap.equivOfIsUnitDet hu).surjective ⟨q,hq⟩
  have eq : ∑ i, (b.repr x) i • (f i t).val = q := by
    rw [LinearMap.equivOfIsUnitDet_apply] at hx
    have hh := congrArg (forms n).subtype ((congrArg L (b.sum_repr x)).trans hx)
    simpa only [L,map_sum,map_smul,Module.Basis.constr_basis,Submodule.subtype_apply] using hh
  rw [← eq]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (hi i t)

theorem split (p : P) : ∃ f g : Detector, ∀ t : Param,
    eval (baseChange t) p = ((eval t f : ℝ) : ℂ) + ((eval t g : ℝ) : ℂ) * Complex.I := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a.re,C a.im,by simp⟩
  | add p q hp hq =>
    obtain ⟨a,b,h₁⟩ := hp
    obtain ⟨c,d,h₂⟩ := hq
    refine ⟨a+c,b+d,fun t => ?_⟩
    simp only [map_add,h₁,h₂,Complex.ofReal_add]
    ring
  | mul_X p i hp =>
    obtain ⟨a,b,hp⟩ := hp
    refine ⟨a*X i,b*X i,fun t => ?_⟩
    simp only [map_mul,hp,eval_X,baseChange,Complex.ofReal_mul]
    ring

theorem real_principal (hg : Allowed G) {s : Param} (hs : EmptyAt G (baseChange s)) :
    ∃ p : Detector, eval s p ≠ 0 ∧ ∀ t, eval t p ≠ 0 → EmptyAt G (baseChange t) := by
  obtain ⟨p,hp,he⟩ := principal hg hs
  obtain ⟨a,b,h⟩ := split p
  have hz (t : Param) (ht : eval (baseChange t) p = 0) : eval t a = 0 ∧ eval t b = 0 := by
    rw [h,Complex.ext_iff] at ht
    simpa using ht
  by_cases ha : eval s a = 0
  · exact ⟨b,fun hb => hp (by simp [h,ha,hb]),fun t ht => he _ (fun he => ht (hz t he).2)⟩
  exact ⟨a,ha,fun t ht => he _ (fun he => ht (hz t he).1)⟩

end K3HermanRings.Elimination
end
