module

public import K3HermanRings.Dynamics.RealEntropy
public import K3HermanRings.Volume.Canonical
import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

/-!
# Forward and two-sided equicontinuity

The product measure gives simultaneous returns to any finite list of open
balls. Apply this to a dense sequence and use forward equicontinuity to
recover the identity locally uniformly.
-/

@[expose] public noncomputable section

namespace K3HermanRings

open Set Filter MeasureTheory Metric
open scoped Topology

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
  {T : X ≃ₜ X} {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

def forwardFatou {Y : Type*} [MetricSpace Y] (f : Y ≃ₜ Y) :=
  interior {x | EquicontinuousAt (fun n : ℕ => f^[n]) x}

private theorem returns (h : MeasurePreserving T μ μ)
    (d : ℕ → X) (k : ℕ) {ε : ℝ} (he : 0 < ε) (N : ℕ) :
    ∃ n > N, ∀ i < k, ∃ z, dist z (d i) < ε ∧ dist (T^[n] z) (d i) < ε := by
  let M := fun _ : Fin k => μ
  let U := fun i : Fin k => ball (d i) ε
  have hp : Measure.pi M (univ.pi U) ≠ 0 := by
    rw [Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      (isOpen_ball.measure_pos μ ⟨d i,mem_ball_self he⟩).ne'
  have hm : MeasurableSet (univ.pi U) :=
    MeasurableSet.pi countable_univ fun i _ => measurableSet_ball
  let f := fun (x : Fin k → X) i => T (x i)
  have hf : MeasurePreserving f (Measure.pi M) (Measure.pi M) :=
    measurePreserving_pi M M (f := fun _ => T) (fun _ => h)
  obtain ⟨x,hx,hf'⟩ := (hf.conservative.frequently_ae_mem_and_frequently_image_mem
    hm.nullMeasurableSet hp).exists
  obtain ⟨n,hn,hn'⟩ := (hf'.and_eventually (eventually_gt_atTop N)).exists
  refine ⟨n,hn',fun i hi => ⟨x ⟨i,hi⟩,hx ⟨i,hi⟩ trivial,?_⟩⟩
  have heq (m : ℕ) : f^[m] x ⟨i,hi⟩ = T^[m] (x ⟨i,hi⟩) := by
    induction m with
    | zero => rfl
    | succ m ih => simp [Function.iterate_succ_apply',f] at ih ⊢; exact ih
  rw [← heq]
  exact hn ⟨i,hi⟩ trivial

theorem forward_recurrence (h : MeasurePreserving T μ μ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformlyOn (fun n => T^[φ n]) id atTop (forwardFatou T) := by
  have : Nonempty X := (MeasureTheory.nonempty_of_isProbabilityMeasure μ)
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq X
  let r : ℕ → ℝ := fun n => 1 / (n+1 : ℝ)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose n hn hret using fun k N => returns h d k (show 0 < r k by unfold r; positivity) N
  let φ : ℕ → ℕ := Nat.rec (n 0 0) (fun k m => n (k+1) m)
  have hs : StrictMono φ := strictMono_nat_of_lt_succ fun k => hn (k+1) (φ k)
  refine ⟨φ,hs,Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε x hx => ?_⟩
  have hc : EquicontinuousAt (fun n : ℕ => T^[n]) x := interior_subset hx
  have ht : Tendsto (fun k => T^[φ k] x) atTop (𝓝 x) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ,hδ,hU⟩ := Metric.mem_nhds_iff.mp
      (Metric.equicontinuousAt_iff_right.mp hc (ε/2) (half_pos hε))
    obtain ⟨i,hi⟩ := hd.exists_dist_lt x (show 0 < min δ (ε/2) / 2 by positivity)
    filter_upwards [eventually_gt_atTop i,
      hr.eventually (gt_mem_nhds (show 0 < min δ (ε/2) / 2 by positivity))] with k hk hsmall
    obtain ⟨z,hz,hz'⟩ : ∃ z, dist z (d i) < r k ∧ dist (T^[φ k] z) (d i) < r k := by
      cases k with
      | zero => omega
      | succ k => exact hret (k+1) (φ k) i hk
    have h₁ : dist z x < δ := by
      linarith [min_le_left δ (ε/2),dist_triangle_right z x (d i)]
    have h₂ : dist (T^[φ k] z) x < ε/2 := by
      linarith [min_le_right δ (ε/2),dist_triangle_right (T^[φ k] z) x (d i)]
    exact lt_of_le_of_lt (dist_triangle _ _ _) (add_halves ε ▸
      add_lt_add (hU (mem_ball.mpr h₁) (φ k)) h₂)
  let U := {y | ∀ n : ℕ, dist (T^[n] x) (T^[n] y) < ε/3}
  have hu : U ∈ 𝓝 x := Metric.equicontinuousAt_iff_right.mp hc _ (by positivity)
  refine ⟨U,mem_nhdsWithin_of_mem_nhds hu,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/3) (by positivity)] with k hk y hy
  have h₀ : dist x y < ε/3 := hy 0
  have h₁ : dist (T^[φ k] x) (T^[φ k] y) < ε/3 := hy _
  change dist y (T^[φ k] y) < ε
  linarith [dist_triangle y x (T^[φ k] y),dist_triangle x (T^[φ k] x) (T^[φ k] y),
    dist_comm x y,dist_comm x (T^[φ k] x)]

theorem fatou_eq_forward (h : MeasurePreserving T μ μ) :
    fatou T = forwardFatou T := by
  apply le_antisymm
  · apply interior_mono
    intro x hx
    have he : EquicontinuousAt (fun n : ℤ => ⇑(T ^ n)) x := hx
    have he' := he.comp (fun k : ℕ => (k:ℤ))
    simpa only [mem_ofPred_eq,Function.comp_def,show ∀ k : ℕ, ⇑(T ^ (k:ℤ)) = T^[k] from
      fun k => funext (iterate_nat T k)] using he'
  obtain ⟨φ,hs,ht⟩ := forward_recurrence h
  refine interior_maximal (fun x hx => ?_) isOpen_interior
  have he : EquicontinuousAt (fun n : ℕ => T^[n]) x := interior_subset hx
  rw [mem_ofPred_eq,Metric.equicontinuousAt_iff_right]
  intro ε hε
  filter_upwards [isOpen_interior.mem_nhds hx,
    Metric.equicontinuousAt_iff_right.mp he (ε/2) (half_pos hε)] with y hy hd n
  have hn (z) (hz : z ∈ forwardFatou T) :
      Tendsto (fun k => (T ^ n) (T^[φ k] z)) atTop (𝓝 ((T ^ n) z)) :=
    ((T ^ n).continuous.tendsto _).comp (ht.tendsto_at hz)
  refine lt_of_le_of_lt (le_of_tendsto ((hn x hx).dist (hn y hy)) ?_) (half_lt_self hε)
  filter_upwards [hs.tendsto_atTop.eventually (eventually_ge_atTop n.natAbs)] with k hk
  have hq (z) : (T ^ n) (T^[φ k] z) = T^[(n + φ k).toNat] z := by
    rw [← iterate_nat,← iterate_nat,Int.toNat_of_nonneg (by omega),zpow_add]
    rfl
  simp only [hq]
  exact (hd _).le

theorem deck_fatou_eq_forward {s : Param} (h : Penteract.Good s) :
    fatou (Deck.T h) = forwardFatou (Deck.T h) :=
  fatou_eq_forward (Volume.deck_invariant h)

end K3HermanRings
end
