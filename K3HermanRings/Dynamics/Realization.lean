module

public import K3HermanRings.Biannulus.Charts
public import K3HermanRings.Dynamics.RealEntropy
import Mathlib.Tactic

/-!
# A single projective example with two disjoint rotation domains

The second parametrization is the first one followed by A. Its
rotation vector is forced by reversibility.
-/

@[expose] public noncomputable section

namespace K3HermanRings

open Graph Projective Penteract Deck Set Dynamics
open scoped Real

structure Realization where
  s : Param
  good : Good s
  a : Phase
  γ : ℝ
  positive : 0 < γ
  dc : DC γ a
  r : ℝ
  j₀ : CPhase → Surface s
  first : Linearizes (T good) r (tor a) j₀
  separate : Disjoint (j₀ '' annuli r) ((A good ∘ j₀) '' annuli r)
  real : realLocus s = j₀ '' core ∪ (A good ∘ j₀) '' core

theorem realize (D : Selected) : Linearizes (T D.good_s) D.radius (tor D.a) D.j₀ := by
  refine ⟨D.radius_pos,D.j₀_chart,?_⟩
  intro u hu
  change u ∈ D.domain at hu
  rw [← D.domain_image] at hu
  obtain ⟨z,hz,rfl⟩ := hu
  rw [spin_wind,D.j₀_step hz]

def exampleOf (D : Selected) : Realization where
  s := D.s
  good := D.good_s
  a := D.a
  γ := D.γ
  positive := D.gamma
  dc := D.dc_a
  r := D.radius
  j₀ := D.j₀
  first := realize D
  separate := by
    rw [disjoint_left]
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
    exact D.different hu hv he.symm
  real := D.both_real

theorem constructed : Nonempty Realization := selected.map exampleOf

namespace Realization

variable (R : Realization)

def j₁ := A R.good ∘ R.j₀
def W₀ := R.j₀ '' annuli R.r
def W₁ := R.j₁ '' annuli R.r
def M₀ := R.j₀ '' core
def M₁ := R.j₁ '' core
def action := T R.good

theorem radian_vector : 0 < 2 * π * R.γ ∧ AngleDC (2 * π * R.γ) (radians R.a) :=
  ⟨mul_pos (by positivity) R.positive,(radians_DC _ _).mpr R.dc⟩

theorem second : Linearizes R.action R.r (tor (-R.a)) R.j₁ := by
  refine ⟨R.first.pos,R.first.chart.post (A R.good) (A_regular R.good) (A_regular R.good),?_⟩
  intro u hu
  change T R.good (A R.good (R.j₀ u)) = A R.good (R.j₀ _)
  rw [reverses,R.first.back hu,tor_neg]

theorem disjoint : Disjoint R.W₀ R.W₁ := R.separate
theorem real_eq : realLocus R.s = R.M₀ ∪ R.M₁ := R.real
theorem open₀ : IsOpen R.W₀ := R.first.chart.open_image
theorem open₁ : IsOpen R.W₁ := R.second.chart.open_image
theorem conn₀ : IsConnected R.W₀ := R.first.connected
theorem conn₁ : IsConnected R.W₁ := R.second.connected
theorem M₀_sub : R.M₀ ⊆ R.W₀ := Set.image_mono (core_sub R.first.pos)
theorem M₁_sub : R.M₁ ⊆ R.W₁ := Set.image_mono (core_sub R.second.pos)
theorem real_disjoint : Disjoint R.M₀ R.M₁ := R.disjoint.mono R.M₀_sub R.M₁_sub
theorem invariant₀ : R.action ⁻¹' R.W₀ = R.W₀ := R.first.preimage
theorem invariant₁ : R.action ⁻¹' R.W₁ = R.W₁ := R.second.preimage
theorem swap_domains : A R.good '' R.W₀ = R.W₁ := image_image _ _ _
theorem swap_tori : A R.good '' R.M₀ = R.M₁ := image_image _ _ _
theorem real_covered : realLocus R.s ⊆ R.W₀ ∪ R.W₁ := by
  rw [R.real_eq]
  exact union_subset_union R.M₀_sub R.M₁_sub
theorem domains_fatou : R.W₀ ∪ R.W₁ ⊆ fatou R.action :=
  union_subset R.first.in_fatou R.second.in_fatou
theorem real_fatou : realLocus R.s ⊆ fatou R.action := R.real_covered.trans R.domains_fatou

theorem real_nonempty : (realLocus R.s).Nonempty := by
  rw [R.real_eq]
  exact R.first.real_connected.nonempty.mono subset_union_left

theorem real_entropy : coverEntropy R.action (realLocus R.s) = 0 :=
  compact_entropy_zero (closed_real _).isCompact R.real_nonempty R.real_fatou

theorem real_action_entropy :
    coverEntropy ((T_regular R.good).maps_real.restrict R.action (realLocus R.s) (realLocus R.s))
      univ = 0 :=
  restricted_entropy_zero (closed_real _).isCompact R.real_nonempty R.real_fatou _

end Realization
end K3HermanRings
end
