module

public import K3HermanRings.Strip.Symmetry
import Mathlib.Tactic

/-!
# Uniformity in the parameters

The compact fundamental rectangle is the one used in KAM-dev.
The floor reduction below also works for predicates invariant under
arbitrary integer translates.
-/

@[expose] public noncomputable section

namespace K3HermanRings

open KAM Set Filter
open scoped Topology

def turn (k : Mode) : CPhase := fun i => (k i : ℂ)

theorem strip_turn {z : CPhase} {r : ℝ} (hz : z ∈ Strip r) (k : Mode) :
    z + turn k ∈ Strip r :=
  add_mem_complexStrip_of_im_eq_zero hz (by simp [turn])

@[simp] theorem turn_neg (k : Mode) : turn (-k) = -turn k := by ext i; simp [turn]

theorem in_box {z : CPhase} {r : ℝ} (hz : z ∈ Strip r) :
    ∃ k : Mode, z + turn k ∈ fundamentalStrip 2 r := by
  refine ⟨fun i => -⌊(z i).re⌋, ?_⟩
  intro i _
  simpa [turn, Int.fract, sub_eq_add_neg] using
    And.intro (show Int.fract (z i).re ∈ Icc (0:ℝ) 1 from
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) (abs_le.mp (hz i).le)

theorem box_sub {r s : ℝ} (h : s < r) : fundamentalStrip 2 s ⊆ Strip r :=
  fun _ hz i => (abs_le.mpr (hz i (mem_univ i)).2).trans_lt h

theorem Regular.turn_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : ℝ} {f : CPhase → E} (h : Regular r f) {z : CPhase} (hz : z ∈ Strip r) (k : Mode) :
    f (z + turn k) = f z := periodic_int_shift h.per k hz

variable {X : Type*} [TopologicalSpace X] {x : X} {r s ε : ℝ} {p : X → Field2}

/-- Joint continuity is required only on the common domain. -/
structure Slice (r : ℝ) (p : X → Field2) (x : X) : Prop where
  regular : Regular r (p x)
  real : RealOnStrip r (p x)
  joint : ∀ z ∈ Strip r, ContinuousAt (fun w : X × CPhase => p w.1 w.2) (x,z)

theorem Slice.mono (h : Slice r p x) (hs : s ≤ r) : Slice s p x :=
  ⟨h.regular.mono hs, h.real.mono hs, fun z hz => h.joint z (strip_mono hs hz)⟩

theorem uniform_difference (hp : ∀ᶠ y in 𝓝 x, Slice r p y) (hs : s < r)
    (he : 0 < ε) : ∀ᶠ y in 𝓝 x, Bound s (p y - p x) ε := by
  have hx := hp.self_of_nhds
  have hb : ∀ᶠ y in 𝓝 x, ∀ z ∈ fundamentalStrip 2 s, ‖p y z - p x z‖ < ε := by
    apply (isCompact_fundamentalStrip 2 s).eventually_forall_of_forall_eventually
    intro z hz
    have hd := hx.joint z (box_sub hs hz)
    have hc := (hx.regular.atPoint (box_sub hs hz)).continuousAt
    have hcont : ContinuousAt (fun w : X × CPhase => ‖p w.1 w.2 - p x w.2‖) (x,z) :=
      (hd.sub (hc.comp continuousAt_snd)).norm
    exact hcont.preimage_mem_nhds (gt_mem_nhds (by simpa using he))
  filter_upwards [hb,hp] with y hy hpy
  intro z hz
  obtain ⟨k,hk⟩ := in_box hz
  have h := hy _ hk
  have hz' := strip_mono hs.le hz
  rw [hpy.regular.turn_eq hz' k, hx.regular.turn_eq hz' k] at h
  exact h.le

end K3HermanRings
end
