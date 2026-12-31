module

public import K3HermanRings.Intersection.Pairing
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic

/-!
# Compactly supported localization

We extend a bump by zero and use compact induction. The construction
works for any linear functional that vanishes on every test function
in a sufficiently small chart.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Intersection

open Set Projective Geometry Filter Metric Penteract
open scoped Topology

variable {s : Param} {U K : Set CPhase} {j : CPhase → Surface s}
  {x : CPhase} {F : Surface s → ℝ}

theorem cutoff (hj : Chart U j) (hx : x ∈ U) {W : Set CPhase} (hw : W ∈ 𝓝 x) :
    ∃ (K L : Set CPhase) (χ : Surface s → ℝ),
      IsCompact K ∧ K ⊆ U ∩ W ∧ j '' L ∈ 𝓝 (j x) ∧ Smooth χ ∧
      (∀ p ∈ j '' L, χ p = 1) ∧ (∀ p ∉ j '' K, χ p = 0) := by
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem (hj.domain.mem_nhds hx) hw)
  let K := closedBall x r
  have hs : K ⊆ U := hb.trans inter_subset_left
  have hc := (isCompact_closedBall x r).image_of_continuousOn (hj.continuousOn.mono hs)
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let L := closedBall x (r/2)
  let χ := (j '' U).indicator (⇑b ∘ coord U j)
  have hz (p) (hp : p ∉ j '' K) : χ p = 0 := by
    by_cases hp' : p ∈ j '' U
    · rw [show χ p = b (coord U j p) from indicator_of_mem hp' _]
      apply b.zero_of_le_dist
      exact le_of_not_gt fun he => hp ⟨_,mem_closedBall.mpr he.le,coord_spec hp'⟩
    · exact indicator_of_notMem hp' _
  refine ⟨K,L,χ,isCompact_closedBall x r,hb,?_,?_,?_,hz⟩
  · rw [← hj.map_nhds hx]
    exact image_mem_map (closedBall_mem_nhds _ (half_pos hr))
  · intro D k hk y hy
    by_cases hp : k y ∈ j '' U
    · have ha := (hj.coord_reads hp).hol (hk.analytic _ hy)
      apply (b.contDiff.contDiffAt.comp y (ha.contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq
      filter_upwards [(hk.analytic _ hy).cont.tendsto.eventually
        (hj.open_image.eventually_mem hp)] with z hz'
      exact indicator_of_mem hz' _
    · have he : k y ∉ j '' K := fun h => hp (image_mono hs h)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(hk.analytic _ hy).cont.tendsto.eventually
        (hc.isClosed.isOpen_compl.eventually_mem he)] with z hz'
      exact hz _ hz'
  · rintro _ ⟨z,hz',rfl⟩
    have hu := hs (closedBall_subset_closedBall (half_lt_self hr).le hz')
    rw [show χ (j z) = b (coord U j (j z)) from indicator_of_mem (mem_image_of_mem _ hu) _,
      hj.coord_apply hu]
    exact b.one_of_mem_closedBall hz'

theorem localize (h : Good s) (P : ∀ {F : Surface s → ℝ}, Smooth F → Prop)
    (hzero : P (Smooth.const 0))
    (hadd : ∀ ⦃F G : Surface s → ℝ⦄ ⦃hf : Smooth F⦄ ⦃hg : Smooth G⦄,
      P hf → P hg → P (hf.add hg))
    (hloc : ∀ p : Surface s, ∃ O ∈ 𝓝 p, ∀ ⦃F : Surface s → ℝ⦄ (hf : Smooth F),
      (∀ p ∉ O, F p = 0) → P hf) (hf : Smooth F) : P hf := by
  let A (S : Set (Surface s)) := ∀ ⦃F : Surface s → ℝ⦄, Smooth F →
    ∃ G : Surface s → ℝ, ∃ hg : Smooth G, P hg ∧ EqOn G F S ∧ ∀ p, F p = 0 → G p = 0
  have ha : A univ := by
    refine isCompact_univ.induction_on (p := A) ?_ ?_ ?_ ?_
    · exact fun _ _ => ⟨_,_,hzero,eqOn_empty _ _,fun _ _ => rfl⟩
    · intro S T hs ht F hF
      obtain ⟨G,hg,hg',he,hz⟩ := ht hF
      exact ⟨G,hg,hg',he.mono hs,hz⟩
    · intro S T hs ht F hF
      obtain ⟨G,hg,hg',he,hz⟩ := hs hF
      obtain ⟨H,hh,hh',he',hz'⟩ := ht (hF.sub hg)
      refine ⟨_,_,hadd hg' hh',?_,?_⟩
      · rintro p (hp|hp)
        · rw [Pi.add_apply,hz' p (sub_eq_zero.mpr (he hp).symm),add_zero,he hp]
        · rw [Pi.add_apply,he' hp,Pi.sub_apply,add_sub_cancel]
      · intro p hp
        rw [Pi.add_apply,hz p hp,hz' p (sub_eq_zero.mpr (hp.trans (hz p hp).symm)),zero_add]
    · intro p _
      obtain ⟨O,ho,hO⟩ := hloc p
      obtain ⟨D,k,u,hu,hk,rfl⟩ := atlas h p
      obtain ⟨K,L,χ,_,hs,hl,hχ,he,hz⟩ := cutoff hk hu
        ((hk.analytic _ hu).cont.preimage_mem_nhds ho)
      refine ⟨_,mem_nhdsWithin_of_mem_nhds hl,?_⟩
      intro F hF
      refine ⟨_,_,hO (hχ.mul hF) ?_,?_,?_⟩
      · intro q hq
        have hn : q ∉ k '' K := fun h => hq (image_subset_iff.mpr (hs.trans inter_subset_right) h)
        exact mul_eq_zero_of_left (hz q hn) _
      · intro q hq
        rw [Pi.mul_apply,he q hq,one_mul]
      · intro q hq
        rw [Pi.mul_apply,hq,mul_zero]
  obtain ⟨G,hg,hg',he,_⟩ := ha hf
  have he' : G = F := funext fun p => he (mem_univ p)
  subst G
  exact hg'

end K3HermanRings.Intersection
end
