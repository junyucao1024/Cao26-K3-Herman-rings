module

public import K3HermanRings.Phase.Rotation
public import K3HermanRings.Projective.Holomorphic
public import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Tactic

/-!
# The two-sided Fatou set and holomorphic linearization

The quantified family is indexed by all integers. Compactness of the
rotation group gives one neighborhood working for every iterate.
-/

@[expose] public noncomputable section

namespace K3HermanRings

open Projective Set Filter
open scoped Topology

def fatou {X : Type*} [MetricSpace X] (T : X ≃ₜ X) : Set X :=
  interior {x | EquicontinuousAt (fun n : ℤ => ⇑(T ^ n)) x}

theorem fatou_open {X : Type*} [MetricSpace X] (T : X ≃ₜ X) : IsOpen (fatou T) :=
  isOpen_interior

variable {s : Param} {T : Surface s ≃ₜ Surface s} {r : ℝ}
  {a : TwoTorus} {j : CPhase → Surface s} {u : CPhase}

structure Linearizes (T : Surface s ≃ₜ Surface s) (r : ℝ) (a : TwoTorus)
    (j : CPhase → Surface s) : Prop where
  pos : 0 < r
  chart : Chart (annuli r) j
  step : ∀ u ∈ annuli r, T (j u) = j (spin a u)

namespace Linearizes

theorem back (h : Linearizes T r a j) (hu : u ∈ annuli r) :
    T.symm (j u) = j (spin (-a) u) := by
  rw [Homeomorph.symm_apply_eq,h.step _ ((spin_mem _).mpr hu),← spin_add,add_neg_cancel,spin_zero]

theorem iterate (h : Linearizes T r a j) (hu : u ∈ annuli r) (n : ℤ) :
    (T ^ n) (j u) = j (spin (n • a) u) := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero,zero_smul,spin_zero]; rfl
  | succ i ih =>
    rw [add_comm,zpow_add,Homeomorph.mul_apply,zpow_one,ih,h.step _ ((spin_mem _).mpr hu),
      add_smul,one_smul,spin_add]
  | pred i ih =>
    rw [sub_eq_add_neg,add_comm,zpow_add,Homeomorph.mul_apply,zpow_neg,zpow_one,ih,
      Homeomorph.inv_apply,h.back ((spin_mem _).mpr hu),add_smul,neg_smul,neg_smul,one_smul,spin_add]

theorem preimage (h : Linearizes T r a j) :
    T ⁻¹' (j '' annuli r) = j '' annuli r := by
  ext p
  constructor
  · rintro ⟨u,hu,he⟩
    exact ⟨_,(spin_mem _).mpr hu,(h.back hu).symm.trans (T.symm_apply_eq.mpr he)⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨_,(spin_mem _).mpr hu,(h.step u hu).symm⟩

theorem equicontinuous (h : Linearizes T r a j) (hu : u ∈ annuli r) :
    EquicontinuousAt (fun b : TwoTorus => j ∘ spin b) u := by
  rw [Metric.equicontinuousAt_iff_right]
  intro ε he
  have hh : ∀ᶠ v in 𝓝 u, ∀ b ∈ (univ : Set TwoTorus), dist (j (spin b u)) (j (spin b v)) < ε := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro b _
    have hj := (h.chart.analytic _ ((spin_mem b).mpr hu)).cont
    have hc : ContinuousAt (fun w : CPhase × TwoTorus => spin w.2 w.1) (u,b) :=
      (spin_cont.comp continuous_swap).continuousAt
    have hd : ContinuousAt (fun w : CPhase × TwoTorus => spin w.2 u) (u,b) :=
      (spin_cont.comp (continuous_snd.prodMk continuous_const)).continuousAt
    have ht := (hj.comp_of_eq hd rfl).dist (hj.comp_of_eq hc rfl)
    exact ht.eventually (gt_mem_nhds (by simpa using he))
  exact hh.mono fun _ h' b => h' b (mem_univ _)

theorem equicontinuous_iterates (h : Linearizes T r a j) (hu : u ∈ annuli r) :
    EquicontinuousAt (fun n : ℤ => ⇑(T ^ n)) (j u) := by
  rw [Metric.equicontinuousAt_iff_right]
  intro ε he
  rw [← h.chart.map_nhds hu,eventually_map]
  filter_upwards [(annuli_open _).eventually_mem hu,
    Metric.equicontinuousAt_iff_right.mp (h.equicontinuous hu) ε he] with v hv h'
  intro n
  rw [h.iterate hu,h.iterate hv]
  exact h' _

theorem in_fatou (h : Linearizes T r a j) : j '' annuli r ⊆ fatou T := by
  apply subset_interior_iff_isOpen.mpr h.chart.open_image |>.trans
  apply interior_mono
  rintro _ ⟨u,hu,rfl⟩
  exact h.equicontinuous_iterates hu

theorem real_compact (h : Linearizes T r a j) : IsCompact (j '' core) := by
  have hc : IsCompact core := phaseExp_range ▸ isCompact_range phaseExp_cont
  exact hc.image_of_continuousOn fun u hu => (h.chart.analytic u
    (core_sub h.pos hu)).cont.continuousWithinAt

theorem real_connected (h : Linearizes T r a j) : IsConnected (j '' core) := by
  have hc : IsConnected core := phaseExp_range ▸ isConnected_range phaseExp_cont
  exact hc.image j fun u hu => (h.chart.analytic u (core_sub h.pos hu)).cont.continuousWithinAt

theorem connected (h : Linearizes T r a j) : IsConnected (j '' annuli r) := by
  have hd : 0 < r / (2 * Real.pi) := by have := h.pos; positivity
  have hc : IsConnected (Strip (r / (2 * Real.pi))) :=
    (KAM.convex_complexStrip _ _).isConnected ⟨_,cpx_mem hd 0⟩
  have he := annuli_image (r / (2 * Real.pi))
  rw [mul_div_cancel₀ _ (show 2 * Real.pi ≠ 0 by positivity)] at he
  have ha : IsConnected (annuli r) := he ▸ (hc.image wind wind_cont.continuousOn)
  exact ha.image j fun u hu => (h.chart.analytic u hu).cont.continuousWithinAt

end Linearizes
end K3HermanRings
end
