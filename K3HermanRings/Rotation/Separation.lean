module

public import K3HermanRings.Rotation.Angular
import Mathlib.Tactic

/-!
# The sign obstruction on a Fatou component

The holomorphic contraction is a nonzero constant on the first
biannulus. Hence it is that constant on the whole component. On the
second biannulus the same rotation action would have the two opposite
generators. Their signs cancel, while the form changes sign.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Rotation

open Projective Geometry Penteract Residue Filter Set Model
open scoped Topology

variable {s : Param} {T : Surface s ≃ₜ Surface s} {a b : TwoTorus}
  {j k : CPhase → Surface s} {r : ℝ} {u : CPhase}

def angularValue (j : CPhase → Surface s) (u : CPhase) :=
  omega j u * det (angular u 0) (angular u 1)

theorem Limit.angular_invariant {f : Surface s → Surface s}
    (hf : Limit T a b f) (hs : Good s) (h : Preserves T) (hj : Linearizes T r a j)
    (hu : u ∈ annuli r) : angularValue j (spin b u) = angularValue j u := by
  have hb := (spin_mem b).mpr hu
  have hy : f (j u) ∈ j '' annuli r := ⟨_,hb,(hf.spins hj hu).symm⟩
  have he : coord (annuli r) j ∘ (f ∘ j) =ᶠ[𝓝 u] spin b := by
    filter_upwards [(annuli_open _).eventually_mem hu] with v hv
    rw [Function.comp_apply,Function.comp_apply,hf.spins hj hv,hj.chart.coord_apply ((spin_mem b).mpr hv)]
  have hv := hf.volume hs h hj.chart hu (hj.in_fatou (mem_image_of_mem j hu)) hj.chart hy
  rw [he.fderiv_eq,hf.spins hj hu,hj.chart.coord_apply hb] at hv
  rw [angularValue,angularValue,spin_field,spin_field,det_map,← mul_assoc,hv]

variable {A : Action (domain T j)}

theorem forward_field (hg : ∀ b, Limit T a b (A.g b)) (hj : Linearizes T r a j)
    (hu : u ∈ annuli r) (i : Digit) :
    A.field (basis i) (annuli r) j u = angular u i := by
  have hp := annuli_sub hj (mem_image_of_mem j hu)
  apply (A.field_deriv _ hj.chart hu hp).unique
  apply (spin_deriv u i).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => by
    dsimp only
    rw [(hg _).spins hj hu,hj.chart.coord_apply ((spin_mem _).mpr hu)]

theorem opposite_field (hg : ∀ b, Limit T a b (A.g b)) (hk : Linearizes T r (-a) k)
    (hu : u ∈ annuli r) (hp : k u ∈ domain T j) (i : Digit) :
    A.field (basis i) (annuli r) k u = -angular u i := by
  apply (A.field_deriv _ hk.chart hu hp).unique
  apply (back_deriv u i).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => by
    dsimp only
    rw [(hg _).neg.spins hk hu,hk.chart.coord_apply ((spin_mem _).mpr hu)]

theorem constant_on_domain (hs : Good s) (h : Preserves T) (hj : Linearizes T r a j)
    (hg : ∀ b, Limit T a b (A.g b)) {H : Surface s → ℂ} (hH : A.Contracts H)
    (ha : AnalyticOnCharts (domain T j) H) :
    ∀ p ∈ domain T j, H p = angularValue j 1 := by
  have he (v) (hv : v ∈ annuli r) : H (j v) = angularValue j v := by
    rw [hH hj.chart hv (annuli_sub hj (mem_image_of_mem j hv)),Action.eval,
      forward_field hg hj hv,forward_field hg hj hv]
    rfl
  have hf : AnalyticOnNhd ℂ (H ∘ j) (annuli r) :=
    fun v hv => ha hj.chart hv (annuli_sub hj (mem_image_of_mem _ hv))
  have hi (b) (v) (hv : v ∈ annuli r) : (H ∘ j) (spin b v) = (H ∘ j) v := by
    rw [Function.comp_apply,Function.comp_apply,he _ ((spin_mem b).mpr hv),he _ hv]
    exact (hg b).angular_invariant hs h hj hv
  have hl : H =ᶠ[𝓝 (j 1)] (fun _ => angularValue j 1) := by
    filter_upwards [hj.chart.open_image.eventually_mem
      (mem_image_of_mem j (one_mem hj.pos))] with p hp
    obtain ⟨v,hv,rfl⟩ := hp
    exact (invariant_constant hj.pos hf hi hv).trans (he _ (one_mem hj.pos))
  exact fun _ hp => Geometry.identity hs (domain_connected _ _) ha
    (fun _ _ _ _ _ _ => analyticAt_const) (base hj) hl hp

theorem distinct (hs : Good s) (h : Preserves T) (hj : Linearizes T r a j)
    (hg : ∀ b, Limit T a b (A.g b)) (hk : Linearizes T r (-a) k)
    (hsign : omega k 1 = -omega j 1) : domain T j ≠ domain T k := by
  intro hd
  have hp : k 1 ∈ domain T j := hd.symm ▸ base hk
  have hu := one_mem hj.pos
  obtain ⟨H,hH,ha⟩ := A.contraction hs
  have he := constant_on_domain hs h hj hg hH ha (k 1) hp
  rw [hH hk.chart hu hp,Action.eval,opposite_field hg hk hu hp,
    opposite_field hg hk hu hp,hsign,angularValue] at he
  have hd' (x y : Vec) : det (-x) (-y) = det x y := by simp [det]
  rw [hd',neg_mul] at he
  exact mul_ne_zero (nonvanishing hs hj.chart hu) (angular_ne (annuli_nonvanishing hu))
    (neg_eq_self.mp he)

end K3HermanRings.Rotation

namespace K3HermanRings.Realization

open Rotation Deck Residue

variable (R : Realization)

def U₀ := domain R.action R.j₀
def U₁ := domain R.action R.j₁

theorem distinct_components : R.U₀ ≠ R.U₁ := by
  obtain ⟨A,hA⟩ := extend R.good (deck R.good) R.first R.dc R.positive
  have hh := R.second
  rw [tor_neg] at hh
  exact distinct R.good (deck R.good) R.first hA hh (A_sign R.good R.first.chart (one_mem R.first.pos))

end K3HermanRings.Realization
end
