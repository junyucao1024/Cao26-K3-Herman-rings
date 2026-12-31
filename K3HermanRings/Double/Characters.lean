module

public import K3HermanRings.Double.Torus
import Mathlib.Tactic

/-! # Linear independence of Laurent characters on the common open set -/

@[expose] public noncomputable section

namespace K3HermanRings.Double

open Projective Geometry Cover Model Penteract Deck Intersection Set Filter Cech MvPolynomial
open scoped Topology

variable {s : Param} {p : Surface s} {e b : Indices}

abbrev Weight := Digit → ℤ
abbrev Key := Weight × Digit
abbrev Torus := Digit → ℂˣ

def mon (a : Weight) (y : Vec) := y 0 ^ (a 0) * y 1 ^ (a 1)

def tag (a : Weight) : Torus →* ℂ where
  toFun u := mon a (fun i => u i)
  map_one' := by simp [mon]
  map_mul' u v := by simp [mon,mul_zpow]; ring

theorem tag_inj : Function.Injective tag := by
  intro a b he
  have ht {n m : ℤ} (h : (2:ℂ)^n = 2^m) : n = m := by
    apply (zpow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
    apply Complex.ofReal_injective
    simpa using h
  let t := Units.mk0 (2:ℂ) (by norm_num)
  funext i
  fin_cases i
  · apply ht
    simpa [tag,mon,t] using DFunLike.congr_fun he ![t,1]
  · apply ht
    simpa [tag,mon,t] using DFunLike.congr_fun he ![1,t]

theorem tag_independent : LinearIndependent ℂ (fun a => ⇑(tag a)) :=
  (linearIndependent_monoidHom Torus ℂ).comp _ tag_inj

theorem mon_unique (s : Param) (L : Finset Weight) (c : Weight → ℂ)
    (he : ∀ p ∈ core s, ∑ a ∈ L, c a * mon a (Y 0 p) = 0) :
    ∀ a ∈ L, c a = 0 := by
  apply linearIndependent_iff'.mp tag_independent L c
  funext u
  let y : Vec := fun i => u i
  obtain ⟨p,hp⟩ := projection_surjective s (proj (fixed 0 y))
  obtain ⟨hu,hy⟩ := of_base hp
  have ht := he p (core_of_Y hu (by rw [hy]; exact fun i => (u i).ne_zero))
  rw [hy] at ht
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  exact ht

theorem mon_cont (hp : p ∈ core s) (a : Weight) :
    ContinuousAt (fun q => mon a (Y 0 q)) p := by
  have hc (i : Digit) := continuousAt_pi.mp (Y_cont (hp 0)) i
  exact ((hc 0).zpow₀ (a 0) (Or.inl (Y_ne hp _ _))).mul
    ((hc 1).zpow₀ (a 1) (Or.inl (Y_ne hp _ _)))

end K3HermanRings.Double
end
