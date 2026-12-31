module

public import K3HermanRings.Intersection.Transition
import Mathlib.Tactic

/-!
# Pairing a form with the pullback of the spherical area

The local density is divided by the square of the residue. This gives
a continuous scalar on the surface to integrate against its volume.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Intersection

open Set Filter MeasureTheory Projective Calculus Residue Penteract Geometry Volume
open scoped Topology

variable {s : Param} {U : Set CPhase} {j : CPhase → Surface s}
  {x : CPhase} (h : Good s)

namespace Form

variable (F : Form s) (G : Pencil s)

def coeff (h : Good s) (F : Form s) (G : Pencil s) (p : Surface s) :=
  let witnesses := (atlas h p).choose_spec
  F.inChart G witnesses.choose witnesses.choose_spec.choose

theorem coord (hj : Chart U j) (hx : x ∈ U) :
    coeff h F G (j x) = F.inChart G j x := by
  let w := (atlas h (j x)).choose_spec
  exact F.change G h hj w.choose_spec.choose_spec.2.1 hx w.choose_spec.choose_spec.1
    w.choose_spec.choose_spec.2.2

theorem product (hj : Chart U j) (hx : x ∈ U) {i : Digit} (hi : (G (j x)).rep i ≠ 0) :
    ‖omega j x‖^2 * coeff h F G (j x) =
      density (G.localFun j i x) * F.val j x (ham (G.localFun j i) x) := by
  rw [coord h F G hj hx,F.chart_eq G hj hx hi,
    mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (nonvanishing h hj hx)))]
  rfl

theorem coeff_cont : Continuous (coeff h F G) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨U,j,x,hx,hj,rfl⟩ := atlas h p
  let i := digit (G (j x))
  have hi : (G (j x)).rep i ≠ 0 := digit_ne _
  have ha : AnalyticAt ℂ (G.localFun j i) x := G.hol (hj.analytic _ hx) hi
  have hc : ContinuousAt (F.localWeight j (G.localFun j i)) x :=
    ((cd_density (n := 1)).continuous.continuousAt.comp ha.continuousAt).mul
      (F.cont hj hx (cd_ham (n := 1) ha).continuousAt)
  have hw := (analytic h hj hx).continuousAt.norm.pow 2
  rw [ContinuousAt,← hj.map_nhds hx,tendsto_map'_iff]
  have he : ContinuousAt (coeff h F G ∘ j) x := by
    apply (hc.div hw (pow_ne_zero 2 (norm_ne_zero_iff.mpr (nonvanishing h hj hx)))).congr_of_eventuallyEq
    filter_upwards [hj.domain.eventually_mem hx,
      (G.cont h).continuousAt.tendsto.comp (hj.analytic _ hx).cont.tendsto |>.eventually
        (Projective.nonvanishing hi)] with z hz h'
    exact (coord h F G hj hz).trans (F.chart_eq G hj hz h')
  exact he

theorem integrable : Integrable (coeff h F G) (area h) :=
  (coeff_cont h F G).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def pair (h : Good s) (F : Form s) (G : Pencil s) :=
  ∫ p, coeff h F G p ∂area h

theorem local_integral {S : Set CPhase} (hj : Chart U j) (hm : MeasurableSet S) (hs : S ⊆ U)
    {i : Digit} (hi : ∀ x ∈ S, (G (j x)).rep i ≠ 0) :
    ∫ p in j '' S, coeff h F G p ∂area h = ∫ x in S,
      density (G.localFun j i x) * F.val j x (ham (G.localFun j i) x) := by
  rw [image_integral_real h hj hm hs (coeff_cont h F G).continuousOn]
  exact setIntegral_congr_fun hm fun x hx => product h F G hj (hs hx) (hi x hx)

end Form

namespace Pencil

variable (F G : Pencil s)

def mixed (h : Good s) (F G : Pencil s) := Form.coeff h F.form G

def mass (h : Good s) (F G : Pencil s) := Form.pair h F.form G

theorem mixed_cont : Continuous (mixed h F G) := Form.coeff_cont _ _ _

theorem mixed_integrable : Integrable (mixed h F G) (area h) := Form.integrable _ _ _

theorem mixed_eq (hj : Chart U j) (hx : x ∈ U) {i l : Digit}
    (hi : (F (j x)).rep i ≠ 0) (hl : (G (j x)).rep l ≠ 0) :
    ‖omega j x‖^2 * mixed h F G (j x) =
      cross (F.localFun j i) (G.localFun j l) x := by
  rw [mixed,Form.product h F.form G hj hx hl]
  change _ * F.normSq j x _ = _
  rw [F.norm_eq (hj.analytic _ hx) hi,cross,jac]
  ring

theorem mixed_chart (hj : Chart U j) (hx : x ∈ U) :
    mixed h F G (j x) =
      cross (F.localFun j (F.index j x)) (G.localFun j (G.index j x)) x / ‖omega j x‖^2 := by
  apply (eq_div_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr (nonvanishing h hj hx)))).mpr
  rw [mul_comm]
  exact mixed_eq h F G hj hx (digit_ne _) (digit_ne _)

theorem mixed_nonneg (p) : 0 ≤ mixed h F G p := by
  obtain ⟨U,j,x,hx,hj,rfl⟩ := atlas h p
  rw [mixed_chart h F G hj hx]
  exact div_nonneg (cross_nonneg _ _ _) (sq_nonneg _)

theorem mixed_symm : mixed h F G = mixed h G F := by
  funext p
  obtain ⟨U,j,x,hx,hj,rfl⟩ := atlas h p
  rw [mixed_chart h F G hj hx,mixed_chart h G F hj hx,cross_symm]

theorem mixed_self : mixed h F F = 0 := by
  funext p
  obtain ⟨U,j,x,hx,hj,rfl⟩ := atlas h p
  rw [mixed_chart h F F hj hx,cross_self]
  simp

theorem mass_eq : mass h F G = ∫ p, mixed h F G p ∂area h := rfl

theorem mass_nonneg : 0 ≤ mass h F G := integral_nonneg (mixed_nonneg h F G)

theorem mass_symm : mass h F G = mass h G F := by rw [mass_eq,mixed_symm,mass_eq]

theorem mass_self : mass h F F = 0 := by rw [mass_eq,mixed_self]; simp

theorem integral_chart {S : Set CPhase} (hj : Chart U j) (hm : MeasurableSet S) (hs : S ⊆ U)
    {i l : Digit} (hi : ∀ x ∈ S, (F (j x)).rep i ≠ 0) (hl : ∀ x ∈ S, (G (j x)).rep l ≠ 0) :
    ∫ p in j '' S, mixed h F G p ∂area h =
      ∫ x in S, cross (F.localFun j i) (G.localFun j l) x := by
  rw [image_integral_real h hj hm hs (mixed_cont h F G).continuousOn]
  exact setIntegral_congr_fun hm fun x hx => mixed_eq h F G hj (hs hx) (hi x hx) (hl x hx)

end Pencil
end K3HermanRings.Intersection
end
