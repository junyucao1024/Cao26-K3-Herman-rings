module

public import K3HermanRings.Cover.Discriminant
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic

/-! # The branch locus meets each ruling -/

@[expose] public noncomputable section

namespace K3HermanRings.Cover

open Projective Model Penteract Filter
open scoped Topology

theorem quartic_vanish {f : Vec → ℂ} (hf : Differentiable ℂ f)
    (hh : ∀ (x : Vec) (a : ℂ), f (a • x) = a^4 * f x) :
    ∃ x, x ≠ 0 ∧ f x = 0 := by
  by_contra! hn
  let v (z : ℂ) : Vec := ![1,z]
  let w (z : ℂ) : Vec := ![z,1]
  have hv : Differentiable ℂ v := by
    apply differentiable_pi.mpr
    intro i; fin_cases i <;> simp [v]
  have hw : Continuous w := by
    apply continuous_pi
    intro i; fin_cases i <;> simp [w] <;> fun_prop
  have hn' (z : ℂ) : f (v z) ≠ 0 := hn _ (rep_ne (i := 0) one_ne_zero)
  have hd : Differentiable ℂ (fun z : ℂ => (f (v z))⁻¹) := by
    exact (hf.comp hv).inv hn'
  have hi : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have ht := (hi.pow 4).div ((hf.continuous.comp hw).continuousAt.tendsto.comp hi)
    (hn (w 0) (rep_ne (i := 1) one_ne_zero))
  rw [zero_pow (by decide : 4 ≠ 0),zero_div] at ht
  apply inv_ne_zero (hn' 0)
  apply hd.apply_eq_of_tendsto_cocompact
  refine ht.congr' ?_
  filter_upwards [(isCompact_singleton (x := (0:ℂ))).compl_mem_cocompact] with z hz
  change z ≠ 0 at hz
  have he : w z⁻¹ = z⁻¹ • v z := by
    funext i
    fin_cases i <;> simp [w,v,hz]
  change z⁻¹ ^ 4 / f (w z⁻¹) = _
  rw [he,hh]
  field_simp

def branchValue (s : Param) (y : VPair) := disc (pencil s y)

theorem branch_diff (s : Param) : Differentiable ℂ (branchValue s) := by
  unfold branchValue
  simp only [disc,delta,polar,quad,det,pencil,eqns_formula]
  fun_prop

theorem branch_scale (s : Param) (y : VPair) (a : Vec) :
    branchValue s (fun i => a i • y i) = (a 0 * a 1)^4 * branchValue s y := by
  have he (x z : Vec) :
      pencil s (fun i => a i • y i) x z = (a 0 * a 1) • pencil s y x z := by
    simpa [pencil] using eqns_scale s ![x,z] y 1 a
  simp only [branchValue,disc,delta,polar,quad,he,det_smul_left,det_smul_right]
  ring

theorem branch_point (s : Param) (w : Vec) : ∃ x, x ≠ 0 ∧ branchValue s ![x,w] = 0 := by
  apply quartic_vanish (f := fun x => branchValue s ![x,w])
  · refine (branch_diff s).comp (show Differentiable ℂ (fun x : Vec => ![x,w]) from ?_)
    apply differentiable_pi.mpr
    intro i; fin_cases i <;> simp
  · intro x a
    have he : (fun i => ![a,(1:ℂ)] i • ![x,w] i) = ![a • x,w] := by
      funext i; fin_cases i <;> simp
    simpa only [he,Matrix.cons_val_zero,Matrix.cons_val_one,mul_one] using
      branch_scale s ![x,w] ![a,1]

theorem exists_fixed {s : Param} (h : Good s) : ∃ p, Deck.A h p = p := by
  obtain ⟨x,hx,he⟩ := branch_point s (basis 0)
  have hv : Valid ![x,(basis 0 : Vec)] := Fin.forall_fin_two.mpr ⟨hx,basis_ne _⟩
  obtain ⟨p,hp⟩ := projection_surjective s (proj ![x,basis 0])
  exact ⟨p,(deck_fixed h hv hp).mpr he⟩

end K3HermanRings.Cover
end
