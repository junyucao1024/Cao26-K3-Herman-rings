module

public import K3HermanRings.Intersection.Norm
public import K3HermanRings.Intersection.Exact
import Mathlib.Tactic

/-!
# A global potential for the resultant identity

The quotient of binary quadratics is a local trivialization factor.
Its squared logarithmic norm cancels the changes of homogeneous
representatives in the four Hermitian metrics.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Intersection

open Projective Cover Penteract Deck Model Filter Calculus
open scoped Topology ContDiff

variable {s : Param} {i : Digit} {p : Surface s} {x y : Vec} {Y : VPair}
  {h : Good s} {c : ℂ}

def metric (x y : Vec) (Y : VPair) (c : ℂ) : ℝ :=
  Real.log (size x) + Real.log (size y) -
    (2 * Real.log (size (Y 0)) + 2 * Real.log (size (Y 1))) + Real.log (‖c‖^2)

def defect (h : Good s) (i : Digit) (p : Surface s) : ℝ :=
  metric (p.val.1 i).rep ((A h p).val.1 i).rep (rep p.val.2)
    (canonical_frames h i p).exists_ratio.choose

theorem log_scale (hx : x ≠ 0) {a : ℂ} (ha : a ≠ 0) :
    Real.log (size (a • x)) = 2 * Real.log ‖a‖ + Real.log (size x) := by
  rw [size_scale,Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr ha)) (size_pos hx).ne',
    Real.log_pow]
  norm_num

theorem metric_scale (hx : x ≠ 0) (hy : y ≠ 0) (hY : Valid Y) (hc : c ≠ 0)
    {a d : ℂ} {b : Vec} (ha : a ≠ 0) (hd : d ≠ 0) (hb : ∀ j, b j ≠ 0) :
    metric (a • x) (d • y) (fun j => b j • Y j) ((b 0*b 1)^2*c/(a*d)) = metric x y Y c := by
  have hn (z : ℂ) (hz : z ≠ 0) := norm_ne_zero_iff.mpr hz
  have h0 := hn _ (hb 0)
  have h1 := hn _ (hb 1)
  have h2 := mul_ne_zero h0 h1
  have h3 := mul_ne_zero (pow_ne_zero 2 h2) (hn _ hc)
  have h4 := mul_ne_zero (hn _ ha) (hn _ hd)
  rw [metric,metric,log_scale hx ha,log_scale hy hd,
    log_scale (hY 0) (hb 0),log_scale (hY 1) (hb 1),
    norm_div,norm_mul,norm_pow,norm_mul,norm_mul,Real.log_pow,Real.log_div h3 h4,
    Real.log_mul (pow_ne_zero 2 h2) (hn _ hc),Real.log_pow,Real.log_mul h0 h1,
    Real.log_mul (hn _ ha) (hn _ hd),Real.log_pow]
  ring

theorem Frames.defect_eq (H : Frames h i p x y Y) (hc : c ≠ 0) (he : Ratio s i Y x y c) :
    defect h i p = metric x y Y c := by
  obtain ⟨a,ha,hx⟩ := represents H.nx H.first
  obtain ⟨d,hd,hy⟩ := represents H.ny H.second
  obtain ⟨b,hb,hY⟩ := scale_rep H.valid H.fixed
  have hh := he.scale ha hd b
  rw [← hx,← hy,← hY] at hh
  have hf := canonical_frames h i p
  rw [defect,hf.unique hf.exists_ratio.choose_spec.2 hh,hx,hy,hY]
  exact metric_scale H.nx H.ny H.valid hc ha hd hb

theorem quad_diff (s : Param) (i : Digit) (u : Vec) :
    Differentiable ℂ (fun Y => quad (system s i Y) u) := by
  simp only [system,quad,det,eqns_formula]
  fun_prop

theorem factors_diff (u : Vec) :
    Differentiable ℂ (fun q : Vec × Vec => factors q.1 q.2 u) := by
  unfold factors det
  fun_prop

variable {j : CPhase → Surface s} {z : CPhase}

theorem local_frames (h : Good s) (i : Digit) (hj : HolAt j z) :
    ∃ X Z : CPhase → Vec, ∃ Y : CPhase → VPair,
      AnalyticAt ℂ X z ∧ AnalyticAt ℂ Z z ∧ AnalyticAt ℂ Y z ∧
      ∀ᶠ t in 𝓝 z, Frames h i (j t) (X t) (Z t) (Y t) := by
  obtain ⟨g,hg,he'⟩ := hj.post (A_regular h)
  obtain ⟨f,hf,he⟩ := hj
  have ha := (ContinuousLinearMap.fst ℂ VPair VPair).analyticAt (f z) |>.comp hf
  have hb := (ContinuousLinearMap.fst ℂ VPair VPair).analyticAt (g z) |>.comp hg
  have hc := (ContinuousLinearMap.snd ℂ VPair VPair).analyticAt (f z) |>.comp hf
  refine ⟨_,_,_,analytic_eval ha i,analytic_eval hb i,hc,?_⟩
  filter_upwards [he,he'] with t ht ht'
  exact ⟨ht.first i,ht'.first i,ht.second,congrFun (congrArg Prod.fst ht.eq) i,
    congrFun (congrArg Prod.fst ht'.eq) i,congrArg Prod.snd ht.eq⟩

theorem local_ratio {X Z : CPhase → Vec} {Y : CPhase → VPair}
    (hx : AnalyticAt ℂ X z) (hz : AnalyticAt ℂ Z z) (hy : AnalyticAt ℂ Y z)
    (hF : ∀ᶠ t in 𝓝 z, Frames h i (j t) (X t) (Z t) (Y t)) :
    ∃ a : Scalar, AnalyticAt ℂ a z ∧ a z ≠ 0 ∧
      ∀ᶠ t in 𝓝 z, defect h i (j t) = metric (X t) (Z t) (Y t) (a t) := by
  have hh := hF.self_of_nhds
  obtain ⟨u,hu⟩ := (system_proper h hh.valid i).quad_nonzero
  obtain ⟨c,_,hc'⟩ := hh.exists_ratio
  have hn : factors (X z) (Z z) u ≠ 0 := right_ne_zero_of_mul ((hc' u) ▸ hu)
  have h₁ := ((quad_diff s i u).differentiableOn.analyticOnNhd_of_finiteDimensional
    isOpen_univ _ (Set.mem_univ _)).comp hy
  have h₂ : AnalyticAt ℂ (fun t => factors (X t) (Z t) u) z :=
    ((factors_diff u).differentiableOn.analyticOnNhd_of_finiteDimensional
      isOpen_univ _ (Set.mem_univ _)).comp (hx.prod hz)
  refine ⟨_,h₁.div h₂ hn,div_ne_zero hu hn,?_⟩
  filter_upwards [hF,h₂.continuousAt.eventually_ne hn] with t ht ht'
  obtain ⟨a,ha,he⟩ := ht.exists_ratio
  have he' : quad (system s i (Y t)) u / factors (X t) (Z t) u = a := (div_eq_iff ht').mpr (he u)
  exact (ht.defect_eq ha he).trans (congrArg (metric _ _ _) he'.symm)

end K3HermanRings.Intersection
end
