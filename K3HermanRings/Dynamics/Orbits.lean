module

public import K3HermanRings.Phase.DenseOrbits
public import K3HermanRings.Dynamics.Tori
import Mathlib.Tactic

/-! # Orbit closures and exclusion of periodic points -/

public noncomputable section

namespace K3HermanRings

open Set Filter
open scoped Topology

theorem spin_free {u : CPhase} (hu : Nonvanishing u) {a : TwoTorus} (he : spin a u = u) :
    a = 0 := by
  apply phaseExp_injective
  rw [phaseExp_zero]
  exact funext fun i => mul_left_cancel₀ (hu i)
    (show u i * phaseExp a i = u i * 1 from (congrFun he i).trans (mul_one _).symm)

namespace Linearizes

variable {s : Param} {r γ : ℝ} {a : Phase} {j : CPhase → Surface s}
  {T : Surface s ≃ₜ Surface s} {p : Surface s}

theorem no_period (h : Linearizes T r (tor a) j) (ha : DC γ a) (hg : 0 < γ)
    (hp : p ∈ j '' annuli r) {n : ℤ} (hn : n ≠ 0) : (T^n) p ≠ p := by
  obtain ⟨u,hu,rfl⟩ := hp
  rw [h.iterate hu]
  exact fun he => ha.not_periodic hg hn (spin_free (annuli_nonvanishing hu)
    (h.chart.inj ((spin_mem _).mpr hu) hu he))

theorem orbit_closure (h : Linearizes T r (tor a) j) (ha : DC γ a) (hg : 0 < γ)
    {u : CPhase} (hu : u ∈ annuli r) :
    closure (range fun n : ℕ => T^[n] (j u)) = range (fun b : TwoTorus => j (spin b u)) := by
  have hc : Continuous (fun b : TwoTorus => j (spin b u)) := by
    apply continuous_iff_continuousAt.mpr
    intro b
    exact (h.chart.analytic _ ((spin_mem b).mpr hu)).cont.comp_of_eq
      (show ContinuousAt (fun c : TwoTorus => spin c u) b from
        (spin_cont.comp (continuous_id.prodMk continuous_const)).continuousAt) rfl
  apply Subset.antisymm
  · refine closure_minimal (range_subset_iff.mpr fun n => ?_) (isCompact_range hc).isClosed
    exact ⟨(n:ℤ) • tor a, by rw [← iterate_nat,h.iterate hu]⟩
  · rintro _ ⟨b,rfl⟩
    obtain ⟨k,_,hk⟩ := ha.approximate hg b
    refine mem_closure_of_tendsto ((hc.tendsto _).comp hk) (Eventually.of_forall fun n => ?_)
    exact ⟨k n, by simp only [Function.comp_apply,← iterate_nat,h.iterate hu]⟩

theorem minimal_on_core (h : Linearizes T r (tor a) j) (ha : DC γ a) (hg : 0 < γ)
    (hp : p ∈ j '' core) : closure (range fun n : ℕ => T^[n] p) = j '' core := by
  obtain ⟨u,hu,rfl⟩ := hp
  rw [h.orbit_closure ha hg (core_sub h.pos hu)]
  refine Subset.antisymm (range_subset_iff.mpr fun b => ⟨_,(spin_core b).mpr hu,rfl⟩) ?_
  rw [← phaseExp_range] at hu ⊢
  obtain ⟨x,rfl⟩ := hu
  rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
  exact ⟨y-x,by simp [spin_phase]⟩

end Linearizes

namespace Realization

variable (R : Realization)

theorem no_period {p : Surface R.s} (hp : p ∈ R.W₀ ∪ R.W₁)
    {n : ℤ} (hn : n ≠ 0) : (R.action^n) p ≠ p :=
  hp.elim (fun h => R.first.no_period R.dc R.positive h hn)
    (fun h => R.second.no_period R.dc.neg R.positive h hn)

theorem no_dense_orbit (p : Surface R.s) : ¬ DenseRange (fun n : ℤ => (R.action^n) p) := by
  intro hd
  obtain ⟨_,hm,⟨m,rfl⟩⟩ := hd.inter_open_nonempty R.W₀ R.open₀ R.conn₀.nonempty
  obtain ⟨_,hn,⟨n,rfl⟩⟩ := hd.inter_open_nonempty R.W₁ R.open₁ R.conn₁.nonempty
  obtain ⟨u,hu,he⟩ := hm
  change R.j₀ u = (R.action ^ m) p at he
  have hw : (R.action^n) p ∈ R.W₀ := by
    rw [← sub_add_cancel n m,zpow_add,Homeomorph.mul_apply,← he]
    exact ⟨_,(spin_mem _).mpr hu,(R.first.iterate hu (n-m)).symm⟩
  exact disjoint_left.mp R.disjoint hw hn

theorem periodic_not_dense :
    ¬ Dense {p : Surface R.s | ∃ n : ℤ, n ≠ 0 ∧ (R.action^n) p = p} := by
  intro hd
  obtain ⟨_,hp,⟨_,hn,he⟩⟩ := hd.inter_open_nonempty R.W₀ R.open₀ R.conn₀.nonempty
  exact R.no_period (Or.inl hp) hn he

end Realization
end K3HermanRings
end
