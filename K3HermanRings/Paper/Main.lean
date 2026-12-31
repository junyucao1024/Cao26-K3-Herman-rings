module

public import K3HermanRings.Numerals
public import K3HermanRings.Paper.Perturbation
public import K3HermanRings.Paper.Herman
public import K3HermanRings.Triple.Equivalence
import Mathlib.Tactic

/-! # Herman rings on projective K3 surfaces -/

@[expose] public noncomputable section

open scoped K3HermanRings.Numerals

namespace K3HermanRings.Paper

open Projective Penteract Set Filter MeasureTheory
open scoped Topology Real ENNReal



/-- Arbitrarily small retunings work for all sufficiently small nonzero scales
of either sign. The annulus width is fixed before the scale is chosen. -/
def Prescribed (v : Param) (α : Phase) (γ : ℝ) :=
  ∀ V ∈ 𝓝 (Smoothing.turns α), ∃ r > (0:ℝ), ∀ᶠ l : ℝ in 𝓝[≠] 0,
    ∃ b ∈ V, ExampleAt (Model.central (Model.tune b) + l • v) α γ r

section Proofs

open Deck Smoothing

/-- Smoothness is tested on all choices of three or four projective factors. -/
theorem detector :
    ∃ Δ : MvPolynomial Word ℝ, Δ ≠ 0 ∧ ∀ s : Param,
      (MvPolynomial.eval s Δ ≠ 0 ↔ Good s) ∧ (Good s ↔ Triple.SmoothModels s) := by
  obtain ⟨Δ,hΔ,h⟩ := Elimination.exact_detector
  exact ⟨Δ,hΔ,fun s => ⟨h s,Triple.good_iff s⟩⟩

/-- The geometry and complex entropy do not require a small perturbation. -/
theorem family (s : Param) (h : Good s) :
    K3 s ∧ PicardBound s ∧ ∃ A B T : Surface s ≃ₜ Surface s,
      DeckPair A B T ∧ ComplexDynamics T ∧
        ∀ ν, Maximizes T ν → Disjoint (ν : Measure (Surface s)).support (fatou T) :=
  ⟨k3 h,picard_bound h,A h,B h,T h,pair h,complex_dynamics h,
    fun _ hn => maximizing_disjoint h ((ks_iff _ _).mp hn)⟩

theorem dense_angles (U : Set Phase) (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ α ∈ U, ∃ γ > (0:ℝ), AngleDC γ α := by
  have hc : Continuous radians := by unfold radians; fun_prop
  obtain ⟨x,hx⟩ := hn
  obtain ⟨a,ha,γ,hγ,hd⟩ := choose_DC (ho.preimage hc)
    ⟨turns x,by rwa [mem_preimage,radians_turns]⟩
  exact ⟨radians a,ha,2*π*γ,by positivity,(radians_DC _ _).mpr hd⟩

/-- An open disk of prescribed Diophantine angles with one smoothing direction. -/
theorem prescribed_rotation :
    ∃ v : Param, v ≠ 0 ∧ ∃ α₀ : Phase, ∃ δ > (0:ℝ), ∀ α ∈ disk α₀ δ,
      (∀ i, |α i| < π) ∧ ∀ γ > (0:ℝ), AngleDC γ α → Prescribed v α γ := by
  obtain ⟨v,hv,x,δ,hδ,h⟩ := Smoothing.prescribed_rotation
  refine ⟨v,hv,x,δ,hδ,?_⟩
  intro α hα
  refine ⟨(h α hα).1,?_⟩
  intro γ hγ hd V hV
  obtain ⟨r,hr,hs⟩ := (h α hα).2 γ hγ hd V hV
  refine ⟨r,hr,?_⟩
  filter_upwards [hs] with l hl
  obtain ⟨b,hb,R,he,hr',ha,hg⟩ := hl
  have hh := realize R
  rw [he,hr',ha,hg] at hh
  exact ⟨b,hb,hh⟩

/-- The real main theorem, component separation, and both corollaries. -/
theorem real_main : ∃ s α γ r, ExampleAt s α γ r :=
  constructed.elim fun R => ⟨_,_,_,_,realize R⟩

/-- The complex main theorem. -/
theorem complex_main :
    ∃ (s : Param) (T : Surface s ≃ₜ Surface s), K3 s ∧ RegularMap T ∧ RegularMap T.symm ∧
      0 < Dynamics.coverEntropy T univ ∧ (fatou T).Nonempty ∧
      ∃ (r γ : ℝ) (α : Phase) (j : CPhase → Surface s), 0 < r ∧ 0 < γ ∧ AngleDC γ α ∧
        Domain T r α j ∧ j '' annuli r ⊆ fatou T ∧
        (∀ p ∈ j '' annuli r, ∀ n : ℤ, n ≠ 0 → (T ^ n) p ≠ p) := by
  obtain ⟨R⟩ := constructed
  exact ⟨R.s,R.action,k3 R.good,T_regular R.good,T_inv_regular R.good,
    entropy_positive R.good,R.real_nonempty.mono R.real_fatou,
    R.r,2*π*R.γ,radians R.a,R.j₀,R.first.pos,R.radian_vector.1,R.radian_vector.2,
    domain R.first R.dc R.positive,R.first.in_fatou,
    fun _ hp _ hn => R.first.no_period R.dc R.positive hp hn⟩

end Proofs
end K3HermanRings.Paper
end
