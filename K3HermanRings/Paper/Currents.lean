module

public import K3HermanRings.Numerals
public import K3HermanRings.Paper.Classes
public import K3HermanRings.Wedge.Support
import Mathlib.Tactic

/-! # Weak limits and local uniform decay on the Fatou set -/

@[expose] public noncomputable section

open scoped K3HermanRings.Numerals

namespace K3HermanRings.Paper

open Projective Penteract Set Filter MeasureTheory
open scoped Topology Real ENNReal

variable {s : Param}

def traceAt (T : Surface s ≃ₜ Surface s) (n : ℤ) (j : CPhase → Surface s) (v x : CPhase) :=
  ∑ i : Fin 4, fs (coordinate i ∘ (T ^ n) ∘ j) x v

/-- Test the normalized pullbacks on compactly supported C² functions
in all charts and all complex directions. -/
def GreenLimits (T : Surface s ≃ₜ Surface s) :=
  ∀ (d : Bool) (v : CPhase) (U K : Set CPhase) (j : CPhase → Surface s),
    Chart U j → IsCompact K → K ⊆ U →
      (MapsTo j K (fatou T) → TendstoUniformlyOn
        (fun n x => Green.q^n * traceAt T (Green.time d n) j v x) (fun _ => 0) atTop K) ∧
      ∀ φ : CPhase → ℝ, (∀ x ∈ K, ContDiffAt ℝ 2 φ x) → (∀ x ∈ U \ K, φ x = 0) →
        ∃ L : ℝ, Tendsto (fun n => Green.q^n *
          ∫ x in K, φ x * traceAt T (Green.time d n) j v x) atTop (𝓝 L) ∧
          ((∀ x ∈ K, 0 ≤ φ x) → 0 ≤ L) ∧ (MapsTo j K (fatou T) → L = 0)

section Proofs

open Deck Green K3HermanRings.Lattice

theorem trace_eq (h : Good s) (n : ℤ) {j : CPhase → Surface s} {x : CPhase}
    (hj : HolAt j x) (v : CPhase) :
    traceAt (T h) n j v x = densityAt h n j v x := by
  unfold traceAt densityAt
  exact Finset.sum_congr rfl fun i _ =>
    fs_eq i (hj.post ((Rotation.deck h).power n).regular) v

theorem green_limits (h : Good s) : GreenLimits (T h) := by
  intro d v U K j hj hk hs
  have he (n : ℤ) (x) (hx : x ∈ K) := trace_eq h n (hj.analytic x (hs hx)) v
  refine ⟨fun hp => ?_,?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (uniform_zero h hj hk hs hp d v) ε hε]
      with n hn x hx
    rw [he _ _ hx]
    exact hn _ hx
  intro φ hφ hz
  let r : Test s := ⟨_,_,hj,K,hk,hs,φ,hφ,hz,v⟩
  refine ⟨r.green h d,?_,r.positive h d,r.vanishes h d⟩
  refine (r.weak h d).congr (fun n => congrArg (Green.q^n * ·) ?_)
  exact setIntegral_congr_fun hk.measurableSet fun x hx => congrArg (φ x * ·) (he _ x hx).symm

end Proofs
end K3HermanRings.Paper
end
