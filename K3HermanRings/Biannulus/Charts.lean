module

public import K3HermanRings.Biannulus.Lifts
import Mathlib.Tactic

/-!
# Inverse charts and openness in the entire projective surface

The local inverse uses the first projection. The deck transformation B
rules out the wrong point of the fiber near the given point.
-/

public noncomputable section

namespace K3HermanRings.Graph.Selected

open Filter Set Projective Deck
open scoped Topology

variable (D : Selected) {z : CPhase}

theorem B_ne (hz : z ∈ Strip D.r) :
    B D.good_s (D.j₀ (wind z)) ≠ D.j₀ (wind z) := by
  let w := z + cpx (-D.a)
  have hw : w ∈ Strip D.r := strip_rot hz _
  have hn := D.different (D.wind_mem hz) (D.wind_mem hw)
  have he : (D.j₀ (wind z)).val.1 = (D.j₁ (wind w)).val.1 := by
    rw [D.j₀_val hz,D.j₁_val hw]
    simp [lowPair,highPair,advance,w]
  rw [B_flips D.good_s he hn]
  exact hn.symm

theorem j₀_inverse (hz : z ∈ Strip D.r) :
    ∃ F, Reads F (D.j₀ (wind z)) ∧ F (D.j₀ (wind z)) = wind z ∧
      ∀ᶠ q in 𝓝 (D.j₀ (wind z)), D.j₀ (F q) = q := by
  obtain ⟨g,hg,hg₀,hg₁⟩ := D.x_inverse hz
  let p := D.j₀ (wind z)
  let a := D.x z
  have hp : p.val.1 = dirs a := congrArg Prod.fst (D.j₀_val hz)
  let θ (q : Surface D.s) := arc a q.val.1
  let F (q : Surface D.s) := wind (g (θ q))
  have he : θ p = a := by rw [show θ p = arc a p.val.1 from rfl,hp,arc_self]
  have hF : F p = wind z := by unfold F; rw [he,hg₀]
  have hR : Reads F p := by
    intro x hx
    have hx' : proj x.1 = dirs a := (congrArg Prod.fst hx.eq).trans hp
    have ha : AnalyticAt ℂ (fun y : Lift => arc a (proj y.1)) x :=
      (arc_proj_analytic hx.first hx').comp (f := Prod.fst) analyticAt_fst
    have hg' : AnalyticAt ℂ g (arc a (proj x.1)) := by rw [hx',arc_self]; exact hg
    refine ⟨fun y => wind (g (arc a (proj y.1))),(wind_analytic _).comp
      (hg'.comp (f := fun y : Lift => arc a (proj y.1)) ha),?_⟩
    exact Eventually.of_forall fun y q hq =>
      congrArg (fun b => wind (g (arc a b))) (congrArg Prod.fst hq.eq)
  refine ⟨F,hR,hF,?_⟩
  have ht : Tendsto (fun q : Surface D.s => q.val.1) (𝓝 p) (𝓝 (dirs a)) := by
    rw [← hp]; exact continuous_subtypeVal.fst.tendsto _
  have hθ : Tendsto θ (𝓝 p) (𝓝 a) := by
    simpa only [arc_self,θ,Function.comp_def] using (arc_cont a).tendsto.comp ht
  have hw : Tendsto (g ∘ θ) (𝓝 p) (𝓝 z) := by
    simpa only [hg₀] using hg.continuousAt.tendsto.comp hθ
  have hj : Tendsto (D.j₀ ∘ F) (𝓝 p) (𝓝 p) :=
    (D.j₀_hol_wind hz).cont.tendsto.comp (by simpa only [hF] using hR.cont.tendsto)
  have hb : ∀ᶠ q in 𝓝 p, B D.good_s (D.j₀ (F q)) ≠ q :=
    ((((B D.good_s).continuous.tendsto p).comp hj).prodMk_nhds tendsto_id).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem (D.B_ne hz))
  filter_upwards [hw.eventually ((strip_open _).eventually_mem hz),ht.eventually (dirs_arc a),
    hθ.eventually hg₁,hb] with q hq h₁ h₂ h₃
  by_contra hn
  apply h₃
  apply B_flips _ _ hn
  change (D.j₀ (wind (g (θ q)))).val.1 = q.val.1
  change g (θ q) ∈ Strip D.r at hq
  rw [D.j₀_val hq]
  change dirs (D.x (g (θ q))) = q.val.1
  rw [h₂]
  exact h₁

theorem j₀_chart : Chart D.domain D.j₀ := by
  refine ⟨D.domain_open,D.j₀_inj,D.j₀_hol,?_⟩
  intro u hu
  rw [← D.domain_image] at hu
  obtain ⟨z,hz,rfl⟩ := hu
  exact D.j₀_inverse hz

theorem j₁_chart : Chart D.domain D.j₁ :=
  D.j₀_chart.post (A D.good_s) (A_regular D.good_s) (A_regular D.good_s)

end K3HermanRings.Graph.Selected
end
