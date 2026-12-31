module

public import K3HermanRings.Projective.Vector
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Tactic

/-! # The topology of the projective line -/

@[expose] public noncomputable section

namespace K3HermanRings.Projective

open Set Filter TopologicalSpace
open scoped Topology

abbrev Nonzero := {v : Vec // v ≠ 0}

theorem quotient_line : IsOpenQuotientMap (Projectivization.mk' ℂ : Nonzero → PLine) :=
  Projectivization.isOpenQuotientMap_mk'

theorem point_nhds {v : Vec} (hv : v ≠ 0) : map point (𝓝 v) = 𝓝 (point v) := by
  let q : Nonzero := ⟨v,hv⟩
  have h : map (Subtype.val : Nonzero → Vec) (𝓝 q) = 𝓝 v :=
    (isOpen_ne_fun continuous_id continuous_const).isOpenMap_subtypeVal.map_nhds_eq
      continuous_subtypeVal.continuousAt
  have he : point ∘ (Subtype.val : Nonzero → Vec) = Projectivization.mk' ℂ :=
    funext fun y => point_of_ne y.property
  rw [← h,map_map,he,quotient_line.map_nhds_eq,point_of_ne hv]
  rfl

theorem point_cont {v : Vec} (hv : v ≠ 0) : ContinuousAt point v := (point_nhds hv).le

instance lineHausdorff : T2Space PLine := by
  rw [t2Space_iff_of_isOpenQuotientMap quotient_line]
  change IsClosed {q : Nonzero × Nonzero |
    Projectivization.mk ℂ q.1.val q.1.property = Projectivization.mk ℂ q.2.val q.2.property}
  have he (v w : Nonzero) : Projectivization.mk ℂ v.val v.property =
      Projectivization.mk ℂ w.val w.property ↔ det v w = 0 := by
    rw [Projectivization.mk_eq_mk_iff',det_span w.property]
  simp only [he]
  exact isClosed_eq (continuous_det (continuous_subtypeVal.comp continuous_fst)
    (continuous_subtypeVal.comp continuous_snd)) continuous_const

instance lineSecondCountable : SecondCountableTopology PLine := 
  Topology.IsOpenQuotientMap.secondCountableTopology quotient_line

instance lineCompact : CompactSpace PLine := by
  have hc : ContinuousOn point (Metric.sphere (0:Vec) 1) := by
    intro v hv
    apply (point_cont _).continuousWithinAt
    rintro rfl
    simp at hv
  have he : point '' Metric.sphere (0:Vec) 1 = univ := by
    refine eq_univ_of_forall fun x => ?_
    let a := ((‖x.rep‖ : ℂ))⁻¹
    have hn := norm_ne_zero_iff.mpr x.rep_ne_zero
    have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hn)
    refine ⟨a • x.rep,?_,(point_smul ha x.rep_ne_zero).trans (point_rep _)⟩
    rw [Metric.mem_sphere,dist_zero_right,norm_smul]
    simp [a,hn]
  exact ⟨he ▸ (isCompact_sphere _ _).image_of_continuousOn hc⟩

/-- Any compatible metric induces the unique compact Hausdorff uniformity. -/
instance lineMetric : MetricSpace PLine := TopologicalSpace.metrizableSpaceMetric PLine

def normRep (i : Digit) (p : PLine) := (p.rep i)⁻¹ • p.rep

variable {i : Digit} {p : PLine} {v : Vec}

theorem rep_ne (h : v i ≠ 0) : v ≠ 0 := fun he => h (congrFun he i)

theorem normRep_point (h : v i ≠ 0) : normRep i (point v) = (v i)⁻¹ • v := by
  obtain ⟨a,ha,hv⟩ := represents (rep_ne h) rfl
  rw [normRep,hv,Pi.smul_apply,smul_eq_mul,smul_smul,mul_inv_rev,inv_mul_cancel_right₀ ha]

theorem normRep_eq (h : p.rep i ≠ 0) : point (normRep i p) = p :=
  (point_smul (inv_ne_zero h) p.rep_ne_zero).trans (point_rep _)

theorem normRep_cont (h : p.rep i ≠ 0) : ContinuousAt (normRep i) p := by
  rw [ContinuousAt,← point_rep p,← point_nhds p.rep_ne_zero,tendsto_map'_iff,point_rep]
  have he : (fun x : Vec => (x i)⁻¹ • x) =ᶠ[𝓝 p.rep] normRep i ∘ point := by
    filter_upwards [(continuous_apply i).continuousAt.eventually_ne h] with y hy
    exact (normRep_point hy).symm
  exact (((continuous_apply i).continuousAt.inv₀ h).smul continuousAt_id).tendsto.congr' he

theorem nonvanishing (h : p.rep i ≠ 0) : ∀ᶠ q in 𝓝 p, q.rep i ≠ 0 := by
  conv => rhs; rw [← point_rep p,← point_nhds p.rep_ne_zero]
  rw [eventually_map]
  filter_upwards [(continuous_apply i).continuousAt.eventually_ne h] with v hv
  obtain ⟨a,ha,he⟩ := represents (rep_ne hv) rfl
  rw [he,Pi.smul_apply,smul_eq_mul]
  exact mul_ne_zero ha hv

end K3HermanRings.Projective
end
