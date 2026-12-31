module

public import K3HermanRings.Picard.Line
import Mathlib.Tactic

/-! # Existence of a twice differentiable Hermitian metric -/

@[expose] public noncomputable section

namespace K3HermanRings.Picard

open Projective Geometry Cover Model Penteract Deck Intersection Pencil Set Filter Calculus MeasureTheory
  K3HermanRings.Lattice Residue Volume
open scoped Topology Real ContDiff

variable {s : Param} {p : Surface s}

namespace Line

variable {ι : Type} (L : Line s ι)

def PartialMetric (S : Set (Surface s)) :=
  ∃ (a : Surface s → ℝ) (φ : ι → Surface s → ℝ), Smooth a ∧
    (∀ i (z : Probe s), z.j z.x ∈ L.U i → ContDiffAt ℝ 2 (φ i ∘ z.j) z.x) ∧
    (∀ i j p, p ∈ L.U i → p ∈ L.U j → φ i p - φ j p = a p * L.ratio i j p) ∧
    (∀ p ∈ S, a p = 1)

variable {L} {S V : Set (Surface s)}

theorem PartialMetric.union (hS : L.PartialMetric S) (hV : L.PartialMetric V) :
    L.PartialMetric (S ∪ V) := by
  obtain ⟨a,φ,ha,hφ,he,hS⟩ := hS
  obtain ⟨b,ψ,hb,hψ,hg,hV⟩ := hV
  refine ⟨a+(1-a)*b,fun i => φ i + (1-a)*ψ i,
    ha.add (((Smooth.const 1).sub ha).mul hb),?_,?_,?_⟩
  · intro i z hz
    exact (hφ i z hz).add ((((Smooth.const 1).sub ha) z.hj z.hx).mul (hψ i z hz))
  · intro i j p hi hj
    simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.one_apply]
    linear_combination he i j p hi hj + (1-a p) * hg i j p hi hj
  rintro p (hp|hp)
  · simp [hS p hp]
  · simp [hV p hp]

variable (L) (h : Good s)

include h in
theorem local_metric (p : Surface s) : ∃ S ∈ 𝓝 p, L.PartialMetric S := by
  obtain ⟨k,hk⟩ := L.cover p
  obtain ⟨U,j,x,hx,hj,rfl⟩ := atlas h p
  obtain ⟨K,D,χ,hK,hs,hd,hχ,he,hz⟩ := cutoff hj hx
    ((hj.analytic _ hx).cont.preimage_mem_nhds ((L.isOpen h k).mem_nhds hk))
  have hc := hK.image_of_continuousOn (hj.continuousOn.mono (hs.trans inter_subset_left))
  have ht : j '' K ⊆ L.U k := image_subset_iff.mpr (hs.trans inter_subset_right)
  refine ⟨_,hd,χ,fun i => χ * L.ratio i k,hχ,?_,?_,he⟩
  · intro i z hi
    by_cases hp : z.j z.x ∈ L.U k
    · exact (hχ z.hj z.hx).mul (L.ratio_cd h z hi hp).1
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(z.hj.analytic _ z.hx).cont.eventually
      (hc.isClosed.isOpen_compl.eventually_mem (show z.j z.x ∉ j '' K from fun h => hp (ht h)))]
      with y hy
    simp [hz _ hy]
  intro i l q hi hl
  simp only [Pi.mul_apply]
  by_cases hq : q ∈ L.U k
  · rw [← L.ratio_add hi hl hq,mul_add,add_sub_cancel_right]
  simp [hz q (fun h => hq (ht h))]

include h in
theorem exists_metric : Nonempty L.Hermitian := by
  have hh : L.PartialMetric univ := by
    refine isCompact_univ.induction_on (p := L.PartialMetric) ?_ ?_ ?_ ?_
    · exact ⟨fun _ => 0,fun _ _ => 0,Smooth.const 0,fun _ _ _ => contDiffAt_const,
        fun _ _ _ _ _ => by simp,by simp⟩
    · rintro S V hs ⟨a,φ,ha,hφ,he,hV⟩
      exact ⟨a,φ,ha,hφ,he,fun p hp => hV p (hs hp)⟩
    · exact fun _ _ => PartialMetric.union
    intro p _
    obtain ⟨S,hS,hS'⟩ := L.local_metric h p
    exact ⟨S,mem_nhdsWithin_of_mem_nhds hS,hS'⟩
  obtain ⟨a,φ,_,hd,he,ha⟩ := hh
  exact ⟨φ,hd,fun i j p hi hj => by rw [he i j p hi hj,ha p trivial,one_mul]⟩

end Line

end K3HermanRings.Picard
end
