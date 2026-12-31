module

public import K3HermanRings.Model.Evaluate
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.Tactic

/-! # Holomorphic dependence of the angular equations -/

public noncomputable section

namespace K3HermanRings.Model

@[fun_prop] theorem sn_diff : Differentiable ℂ sn := by unfold sn; fun_prop
@[fun_prop] theorem cs_diff : Differentiable ℂ cs := by unfold cs; fun_prop

@[fun_prop] theorem cayley_entry (i : Digit) : Differentiable ℂ (fun z => cayley z i) := by
  fin_cases i
  · exact cs_diff
  · exact sn_diff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {x y b : E → CPhase} {l : E → ℂ}

theorem diff_angles (v : Param) (hx : Differentiable ℂ x) (hy : Differentiable ℂ y) :
    Differentiable ℂ (fun e => angles v (x e) (y e)) := by
  apply differentiable_pi.mpr
  intro i
  let A (k : Word) (e : E) := (v k : ℂ) * (cayley (x e 0) (k 0) * cayley (y e 0) (k 1) *
    cayley (x e 1) (k 2) * cayley (y e 1) (k 3) * (basis i (k 4) : ℂ))
  have he : (fun e => angles v (x e) (y e) i) = ∑ k, A k := by
    funext e
    rw [Finset.sum_apply]
    exact angles_formula v _ _ i
  rw [he]
  apply Differentiable.sum
  intro k _
  have hx' := differentiable_pi.mp hx
  have hy' := differentiable_pi.mp hy
  have hxy := ((cayley_entry (k 0)).comp (hx' 0)).mul ((cayley_entry (k 1)).comp (hy' 0))
  have hxyz := hxy.mul ((cayley_entry (k 2)).comp (hx' 1))
  have hxyzw := hxyz.mul ((cayley_entry (k 3)).comp (hy' 1))
  exact (differentiable_const _).mul (hxyzw.mul (differentiable_const _))

theorem diff_products (hb : Differentiable ℂ b) (hx : Differentiable ℂ x) :
    Differentiable ℂ (fun e => products (b e) (x e)) := by
  apply differentiable_pi.mpr
  rw [Fin.forall_fin_two]
  have hb' := differentiable_pi.mp hb
  have hx' := differentiable_pi.mp hx
  exact ⟨(sn_diff.comp (hx' 0)).mul (sn_diff.comp ((hx' 1).sub (hb' 1))),
    (sn_diff.comp ((hx' 0).sub (hb' 0))).mul (sn_diff.comp (hx' 1))⟩

theorem diff_weight (hb : Differentiable ℂ b) (hx : Differentiable ℂ x) :
    Differentiable ℂ (fun e => weight (b e) (x e)) := by
  apply differentiable_pi.mpr
  rw [Fin.forall_fin_two]
  have hb' := differentiable_pi.mp hb
  have hx' := differentiable_pi.mp hx
  exact ⟨(cs_diff.comp (hb' 1)).mul (hx' 0),(cs_diff.comp (hb' 0)).mul (hx' 1)⟩

theorem diff_deformed (v : Param) (hl : Differentiable ℂ l) (hb : Differentiable ℂ b)
    (hx : Differentiable ℂ x) (hy : Differentiable ℂ y) :
    Differentiable ℂ (fun e => deformed v (l e) (b e) (x e) (y e)) :=
  (diff_products hb (hx.sub hy)).add (hl.smul (diff_weight hb (diff_angles v hx hy)))

end K3HermanRings.Model
end
