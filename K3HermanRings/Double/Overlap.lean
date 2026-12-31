module

public import K3HermanRings.Double.Series
public import K3HermanRings.Cech.Denominators
import Mathlib.Tactic

/-! # The Laurent support of a regular function on an overlap -/

@[expose] public noncomputable section

namespace K3HermanRings.Double

open Projective Geometry Cover Model Penteract Deck Intersection Set Filter Cech MvPolynomial
open scoped Topology

variable {s : Param} {p : Surface s} {e b : Indices}

def offset (e b : Indices) (n : ℕ) : Weight := fun i => if e i = b i then 0 else -(n:ℤ)

theorem offset_eval (h : Good s) (e b : Indices) (n : ℕ) (p : Surface s) :
    mon (offset e b n) (Y e p) = (((chart h e).ev p (switch e b))^n)⁻¹ := by
  have he (i : Digit) : Y e p i ^ (offset e b n i) = ((denom e b (Y e p) i)^n)⁻¹ := by
    unfold denom offset
    split <;> simp
  rw [mon,he,he,switch,map_mul,factor_eval,factor_eval,mul_pow,mul_inv]

theorem overlap_series (h : Good s) {f : Surface s → ℂ} (hf : Regular h f (U s e ∩ U s b)) :
    Series e b f := by
  have hh := hf e
  rw [← principal h] at hh
  obtain ⟨n,r,hr⟩ := hh.clear
  obtain ⟨u,v,he⟩ := quadratic s e r
  have hk (j : Digit) (i : Digit) (hi : e i = b i) :
      0 ≤ ((offset e b n,j) : Key).1 i := by simp [offset,hi]
  refine ((plane s e b u _ (hk 0)).add (plane s e b v _ (hk 1))).congr ?_
  intro x hx
  have hd : x ∈ (chart h e).D (switch e b) := by rw [principal]; exact ⟨hx e,hx b⟩
  have hz : f x * ((chart h e).ev x (switch e b))^n = aeval (xyz e x) r := hr x hd
  rw [he x (hx e)] at hz
  simp only [localTerm,offset_eval h,Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one]
  have hz := (eq_div_iff (pow_ne_zero n hd.2)).mpr hz
  rw [hz,div_eq_mul_inv]
  ring

end K3HermanRings.Double
end
