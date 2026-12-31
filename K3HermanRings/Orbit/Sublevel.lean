module

public import K3HermanRings.Orbit.Immersion
import Mathlib.Tactic

/-!
# Compact sublevel sets inside one complex chart

We cut out a small Euclidean ball in the target of the entire pencil
system. The bound on the affine coordinates prevents escape at poles.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Orbit

open Projective Intersection Metric Set Filter K3HermanRings.Lattice Penteract Monotonicity
open scoped Topology

variable {s : Param} {j : CPhase → Surface s} {U : Set CPhase}
  {ι : Type} [Fintype ι] {P : ι → Pencil s} {b : ι → Digit} {p q : Surface s} {r : ℝ}

def valid (P : ι → Pencil s) (b : ι → Digit) (p : Surface s) :=
  ∀ i, (P i p).rep (b i) ≠ 0

def inside (P : ι → Pencil s) (b : ι → Digit) (p : Surface s) :=
  ∀ i, P i p ∈ box (b i) 1

def distSq (P : ι → Pencil s) (b : ι → Digit) (p q : Surface s) :=
  ∑ i, ‖affine (b i) (P i q) - affine (b i) (P i p)‖^2

def chunk (P : ι → Pencil s) (b : ι → Digit) (p : Surface s) (r : ℝ) :=
  {q | valid P b q ∧ distSq P b p q ≤ r^2}

omit [Fintype ι] in
theorem inside.valid (hp : inside P b p) : valid P b p := fun i => (box_iff.mp (hp i)).1

theorem valid_event (h : Good s) (hp : valid P b p) : ∀ᶠ q in 𝓝 p, valid P b q :=
  eventually_all.mpr fun i => ((P i).cont h).continuousAt.tendsto.eventually (nonvanishing (hp i))

theorem chunk_dist (hr : 0 < r) (hq : q ∈ chunk P b p r) (i : ι) :
    ‖affine (b i) (P i q) - affine (b i) (P i p)‖ ≤ r := by
  have he := Finset.single_le_sum
    (f := fun k => ‖affine (b k) (P k q) - affine (b k) (P k p)‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact le_of_sq_le_sq (he.trans hq.2) hr.le

theorem chunk_bound (hr : 0 < r) (hr' : r ≤ 1) (hp : inside P b p)
    (hq : q ∈ chunk P b p r) (i : ι) : ‖affine (b i) (P i q)‖ ≤ 2 := by
  linarith [norm_le_norm_sub_add (affine (b i) (P i q)) (affine (b i) (P i p)),
    chunk_dist hr hq i,(box_iff.mp (hp i)).2]

theorem compact_chunk (h : Good s) (hr : 0 < r) (hr' : r ≤ 1) (hp : inside P b p) :
    IsCompact (chunk P b p r) := by
  let C := {q : Surface s | ∀ i, P i q ∈ box (b i) 2}
  have hc : IsClosed C := by
    unfold C
    rw [ofPred_forall]
    exact isClosed_iInter fun i => (compact_box _ _).isClosed.preimage ((P i).cont h)
  have he : chunk P b p r = {q | q ∈ C ∧ distSq P b p q ≤ r^2} := by
    ext q
    exact ⟨fun hq => ⟨fun i => box_iff.mpr ⟨hq.1 i,chunk_bound hr hr' hp hq i⟩,hq.2⟩,
      fun hq => ⟨fun i => (box_iff.mp (hq.1 i)).1,hq.2⟩⟩
  rw [he]
  refine (hc.isClosed_le ?_ continuousOn_const).isCompact
  refine continuousOn_finsetSum _ fun i _ => ?_
  exact fun q hq => ((((affine_cont (box_iff.mp (hq i)).1).comp
    ((P i).cont h).continuousAt).sub continuousAt_const).norm.pow 2).continuousWithinAt

theorem chart_chunk (h : Good s) (hr : 0 < r) (hr' : r ≤ 1) (hp : inside P b p)
    (hj : Chart U j) (hs : chunk P b p r ⊆ j '' U) :
    ∃ V K : Set CPhase, Patch (centered P b p j) V K (r^2) ∧ V ⊆ U ∧
      (∀ x ∈ U, valid P b (j x) → x ∈ V) ∧ j '' K = chunk P b p r := by
  let V := {x | x ∈ U ∧ valid P b (j x)}
  let K := coord U j '' chunk P b p r
  have hc : IsCompact K := (compact_chunk h hr hr' hp).image_of_continuousOn
    (fun _ hx => (hj.coord_cont (hs hx)).continuousWithinAt)
  have ho : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact (hj.domain.eventually_mem hx.1).and
      ((hj.analytic x hx.1).cont.tendsto.eventually (valid_event h hx.2))
  have he (x) : x ∈ K ↔ x ∈ V ∧ radius (centered P b p j) x ≤ r^2 := by
    change x ∈ K ↔ (x ∈ U ∧ valid P b (j x)) ∧ distSq P b p (j x) ≤ r^2
    constructor
    · rintro ⟨q,hq,rfl⟩
      rw [coord_spec (hs hq)]
      exact ⟨⟨coord_mem (hs hq),hq.1⟩,hq.2⟩
    · exact fun hx => ⟨j x,⟨hx.1.2,hx.2⟩,hj.coord_apply hx.1.1⟩
  refine ⟨V,K,⟨by positivity,ho,hc,he,fun x hx i => ?_⟩,
    fun _ hx => hx.1,fun _ hx hy => ⟨hx,hy⟩,?_⟩
  · have hv := ((he x).mp hx).1
    exact centered_hol P b p (hj.analytic _ hv.1) (hv.2 i)
  · unfold K
    rw [image_image]
    exact (image_congr (g := id) fun _ hq => coord_spec (hs hq)).trans (image_id _)

end K3HermanRings.Orbit
end
