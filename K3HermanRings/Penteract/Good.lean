module

public import K3HermanRings.Penteract.Incidence
import Mathlib.Tactic

/-! # A nonempty real principal open inside the good locus -/

public noncomputable section

namespace K3HermanRings.Penteract

open MvPolynomial Finset

theorem critical_detector :
    ∃ p : Detector, p ≠ 0 ∧ ∀ s : Tensor5 ℂ, Critical s → aeval s p = 0 := by
  have h (d : Word) := avoid d univ (jet d) (by rw [jet_card]; simp [Slot])
  obtain ⟨p,hp,hz⟩ := combine (fun d => Incidence d univ (jet d)) h
  exact ⟨p,hp,fun s hs => hz s hs.in_chart⟩

theorem rank_detector :
    ∃ p : Detector, p ≠ 0 ∧ ∀ s : Tensor5 ℂ, RankZero s → aeval s p = 0 := by
  let I := {ij : Slot × Slot // ij.1 ≠ ij.2}
  let P := fun ij : I => fun s => ∃ d,
    Incidence d (fixedSlots ij.val.1 ij.val.2) (face d ij.val.1 ij.val.2) s
  have h : ∀ ij : I, ∃ p : Detector, p ≠ 0 ∧ ∀ s : Tensor5 ℂ, P ij s → aeval s p = 0 := by
    intro ij
    apply combine (fun d => Incidence d (fixedSlots ij.val.1 ij.val.2) (face d ij.val.1 ij.val.2))
    intro d
    apply avoid
    rw [fixedSlots_card ij.property,face_card d ij.property]
    norm_num
  obtain ⟨p,hp,hz⟩ := combine P h
  refine ⟨p,hp,fun s hs => ?_⟩
  obtain ⟨i,j,hn,hd⟩ := hs.in_chart
  exact hz s ⟨⟨(i,j),hn⟩,hd⟩

theorem eval_baseChange (s : Param) (p : Detector) :
    aeval (baseChange s) p = ((eval s p : ℝ) : ℂ) := by
  have h : aeval (R := ℝ) (baseChange s) =
      (Algebra.ofId ℝ ℂ).comp (aeval (R := ℝ) s) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [baseChange]
  rw [h, AlgHom.comp_apply, aeval_eq_eval]
  rfl

/-- A single polynomial suffices. It need not vanish at every excluded
point of a prescribed larger open set. -/
theorem good_detector :
    ∃ p : Detector, p ≠ 0 ∧ ∀ s : Param, eval s p ≠ 0 → Good s := by
  obtain ⟨p,hp,hc⟩ := critical_detector
  obtain ⟨q,hq,hr⟩ := rank_detector
  refine ⟨p*q,mul_ne_zero hp hq,fun s hs => ?_⟩
  have hn : aeval (baseChange s) (p*q) ≠ 0 := by rw [eval_baseChange]; exact_mod_cast hs
  rw [map_mul] at hn
  exact ⟨fun h => hn (by rw [hc _ h,zero_mul]), fun h => hn (by rw [hr _ h,mul_zero])⟩

theorem exists_nonvanishing {p : Detector} (hp : p ≠ 0) : ∃ s : Param, eval s p ≠ 0 := by
  by_contra! h
  exact hp (MvPolynomial.funext fun s => by rw [h, map_zero])

theorem exists_good : ∃ s : Param, Good s := by
  obtain ⟨p,hp,hs⟩ := good_detector
  obtain ⟨s,h⟩ := exists_nonvanishing hp
  exact ⟨s,hs s h⟩

end K3HermanRings.Penteract
end
