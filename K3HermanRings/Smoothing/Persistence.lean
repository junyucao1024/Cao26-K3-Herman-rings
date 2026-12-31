module

public import K3HermanRings.Numerals
public import K3HermanRings.Smoothing.Rank
public import K3HermanRings.Smoothing.Isotopy
public import K3HermanRings.Smoothing.Disk
import Mathlib.Tactic

/-! # Persistence on a closed disk for an arbitrary direction -/

@[expose] public noncomputable section

open scoped K3HermanRings.Numerals

namespace K3HermanRings.Smoothing

open Projective Model Penteract Graph Deck Set Filter Metric
open scoped Topology Real



theorem closure_disk {x : Phase} {r : ℝ} (hr : 0 < r) :
    closure (disk x r) ⊆ closedBall x r :=
  closure_minimal ((disk_sub x hr).trans ball_subset_closedBall) isClosed_closedBall

theorem good_direction {B : Set Phase} (ho : IsOpen B) (hb : B.Nonempty) :
    ∃ v : Param, v ≠ 0 ∧ ∃ t : Phase, ∃ δ > (0:ℝ), closure (disk t δ) ⊆ B ∧
      ∀ x ∈ closure (disk t δ), ∀ l : ℝ, 0 < |l| → |l| < δ → Good (central x + l • v) := by
  obtain ⟨x,hx⟩ := hb
  obtain ⟨v,hv,t,δ,hδ,hs,hg⟩ := uniform_ball ho central_continuous.continuousOn hx
    (central_not_good _)
  exact ⟨v,hv,t,δ,hδ,(closure_disk hδ).trans hs,fun _ h l hl hd =>
    hg _ (closure_disk hδ h) l (abs_pos.mp hl) hd.le⟩

theorem persistence (v : Param) {t : Phase} (ht : ∀ i, t i ≠ 0) :
    ∃ S : Family, S.v = v ∧ S.a = frequency t ∧ ∃ δ > (0:ℝ), ∀ w ∈ closure (disk t δ),
    AtCenter S.left (frequency w) ∧ AtCenter S.right (frequency w) ∧
      ∀ l : ℝ, |l| ≤ δ → RegularReal (central w + l • v) ∧
      ∃ h : S.Ready (param (l,w)), Isotopic (f h) := by
  obtain ⟨S,hv,ha,hR,hC⟩ := Family.prepare_graphs v (frequency_mem ht)
  subst v
  have hp := (analytic_param (0,t)).continuousAt.tendsto.eventually hR
  have hw := (analytic_frequency t).continuousAt.tendsto.eventually hC
  have hc : Continuous (fiber S) := (central_continuous.comp continuous_snd).add
    (continuous_fst.smul continuous_const)
  have hs : fiber S (0,t) = central t := by simp [fiber]
  have hh := hc.continuousAt.tendsto.eventually (show ∀ᶠ s in 𝓝 (fiber S (0,t)), RegularReal s
    by rw [hs]; exact regular_near ht)
  have h₀ : ∀ᶠ u : Params in 𝓝 (0,t),
      AtCenter S.left (frequency u.2) ∧ AtCenter S.right (frequency u.2) :=
    (continuous_snd.tendsto ((0:ℝ),t)).eventually hw
  obtain ⟨δ,hδ,hp'⟩ := nhds_basis_closedBall.eventually_iff.mp (h₀.and (hp.and hh))
  refine ⟨S,rfl,ha,δ,hδ,fun w hw => ?_⟩
  have hw' (l : ℝ) (hl : |l| ≤ δ) : (l,w) ∈ closedBall ((0:ℝ),t) δ := by
    rw [mem_closedBall,Prod.dist_eq,max_le_iff]
    exact ⟨by simpa using hl,closure_disk hδ hw⟩
  have hb := (hp' (hw' 0 (by simpa using hδ.le))).1
  refine ⟨hb.1,hb.2,fun l hl => ?_⟩
  obtain ⟨h,hr⟩ := (hp' (hw' l hl)).2
  refine ⟨hr,h,isotopy h hb.1 (fun r hr => (hp' (hw' (r*l) ?_)).2.1)⟩
  rw [abs_mul,abs_of_nonneg hr.1]
  exact (mul_le_of_le_one_left (abs_nonneg l) hr.2).trans hl

end K3HermanRings.Smoothing
end
