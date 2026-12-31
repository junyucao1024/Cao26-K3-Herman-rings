module

public import K3HermanRings.Geometry.Uniqueness
public import K3HermanRings.Residue.Sign
import Mathlib.Tactic

/-!
# Holomorphic two-forms on the complete intersection

A form is specified by its coefficient in every holomorphic chart,
subject to the usual determinant rule. Dividing by the nowhere zero
residue gives a scalar function. Compactness and connectedness turn
the local quotients into a single constant.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Residue

open Projective Penteract Geometry Deck Set Filter
open scoped Topology

structure TwoForm (s : Param) where
  val : (CPhase → Surface s) → CPhase → ℂ
  hol : ∀ ⦃U j⦄, Chart U j → ∀ ⦃u⦄, u ∈ U → AnalyticAt ℂ (val j) u
  pull : ∀ ⦃U V j k u v⦄, Chart U j → Chart V k → u ∈ U → v ∈ V →
    ∀ g : CPhase → CPhase, AnalyticAt ℂ g v → g v = u → k =ᶠ[𝓝 v] j ∘ g →
      val k v = val j u * (fderiv ℂ g v).det

variable {s : Param} {U V : Set CPhase} {j k : CPhase → Surface s} {u v : CPhase}

def canonical (h : Good s) : TwoForm s where
  val := omega
  hol := fun _ _ hj _ hu => analytic h hj hu
  pull := fun _ _ _ _ _ _ hj hk hu hv _ =>
    pullback h (hj.analytic _ hu) (hk.analytic _ hv)

namespace TwoForm

variable (η : TwoForm s) (h : Good s)
include h

theorem compare (hj : Chart U j) (hk : Chart V k) (hu : u ∈ U) (hv : v ∈ V)
    (he : k v = j u) :
    η.val k v / omega k v = η.val j u / omega j u := by
  obtain ⟨g,hg,hg',hr⟩ := hj.transition hu (hk.analytic _ hv) he
  have ht : k =ᶠ[𝓝 v] j ∘ g := hr.mono fun _ hy => hy.2.symm
  have hd := pullback h (hj.analytic _ hu) (hk.analytic _ hv) hg hg' ht
  have hn := right_ne_zero_of_mul (hd ▸ nonvanishing h hk hv :
    omega j u * (fderiv ℂ g v).det ≠ 0)
  rw [η.pull hj hk hu hv g hg hg' ht,hd,mul_div_mul_right _ _ hn]

theorem ratio :
    ∃ f : Surface s → ℂ, AnalyticOnCharts univ f ∧
      ∀ ⦃U j⦄, Chart U j → ∀ ⦃u⦄, u ∈ U → f (j u) = η.val j u / omega j u := by
  choose D a b hb ha he using atlas h
  let f (p : Surface s) : ℂ := η.val (a p) (b p) / omega (a p) (b p)
  have hf (U j) (hj : Chart U j) (u) (hu : u ∈ U) : f (j u) = η.val j u / omega j u :=
    η.compare h hj (ha _) hu (hb _) (he _)
  refine ⟨f,?_,hf⟩
  intro U j hj u hu _
  refine ((η.hol hj hu).div (analytic h hj hu) (nonvanishing h hj hu)).congr ?_
  filter_upwards [hj.domain.eventually_mem hu] with v hv
  exact (hf _ _ hj v hv).symm

theorem scalar :
    ∃! c : ℂ, ∀ ⦃U j⦄, Chart U j → ∀ ⦃u⦄, u ∈ U → η.val j u = c * omega j u := by
  obtain ⟨f,hf,he⟩ := η.ratio h
  obtain ⟨c,hc⟩ := Geometry.constant h hf
  have hv (U j) (hj : Chart U j) (u) (hu : u ∈ U) : η.val j u = c * omega j u :=
    (div_eq_iff (nonvanishing h hj hu)).mp ((he hj hu).symm.trans (hc _))
  refine ⟨c,hv,?_⟩
  intro d hd
  obtain ⟨p,_⟩ := Cover.exists_fixed h
  obtain ⟨U,j,u,hu,hj,_⟩ := atlas h p
  exact mul_right_cancel₀ (nonvanishing h hj hu) ((hd hj hu).symm.trans (hv _ _ hj _ hu))

theorem signs (hj : Chart U j) (hu : u ∈ U) :
    η.val (A h ∘ j) u = -η.val j u ∧ η.val (B h ∘ j) u = -η.val j u ∧
      η.val (T h ∘ j) u = η.val j u := by
  obtain ⟨c,hc,_⟩ := η.scalar h
  have ha := hj.post (A h) (A_regular h) (by rw [symm_A]; exact A_regular h)
  have hb := hj.post (B h) (B_regular h) (by rw [symm_B]; exact B_regular h)
  have ht := hj.post (T h) (T_regular h) (T_inv_regular h)
  rw [hc ha hu,hc hb hu,hc ht hu,hc hj hu,A_sign h hj hu,B_sign h hj hu,T_preserves h hj hu]
  simp

end TwoForm
end K3HermanRings.Residue
end
