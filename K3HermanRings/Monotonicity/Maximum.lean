module

public import K3HermanRings.Monotonicity.Integral
public import K3HermanRings.Intersection.Image
import Mathlib.Tactic

/-!
# Choosing a maximal minor

The inverse of a largest two-coordinate projection normalizes the
first derivatives of every component. Only a qualitative inverse
function theorem is needed.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Monotonicity

open Set Filter Calculus Intersection Residue Geometry
open scoped Topology

variable {ι : Type} [Fintype ι] {f : ι → Scalar} {x : CPhase}

theorem packed_analytic {a b : Scalar} (ha : AnalyticAt ℂ a x) (hb : AnalyticAt ℂ b x) :
    AnalyticAt ℂ (packed a b) x := by
  have he : packed a b = fun y => a y • e 0 + b y • e 1 := funext fun y =>
    Cover.expand_basis (packed a b y)
  rw [he]
  exact (ha.smul analyticAt_const).add (hb.smul analyticAt_const)

theorem cramer (a b c : Scalar) (x v : CPhase) :
    jac a b x * fderiv ℂ c x v =
      jac c b x * fderiv ℂ a x v + jac a c x * fderiv ℂ b x v := by
  rw [Cover.expand_basis v]
  simp only [map_add,map_smul,smul_eq_mul,jac_eq,d,e]
  ring

structure Maximal (f : ι → Scalar) (x : CPhase) (a b : ι) : Prop where
  pos : 0 < ‖jac (f a) (f b) x‖
  le : ∀ i j, ‖jac (f i) (f j) x‖ ≤ ‖jac (f a) (f b) x‖

theorem maximal (h : ∃ i j, jac (f i) (f j) x ≠ 0) : ∃ a b, Maximal f x a b := by
  obtain ⟨i,j,he⟩ := h
  obtain ⟨⟨a,b⟩,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun ij : ι × ι => ‖jac (f ij.1) (f ij.2) x‖) ⟨(i,j),Finset.mem_univ _⟩
  exact ⟨a,b,(norm_pos_iff.mpr he).trans_le (hm (i,j) (Finset.mem_univ _)),
    fun i j => hm (i,j) (Finset.mem_univ _)⟩

variable {a b : ι}

omit [Fintype ι] in
theorem Maximal.derivative (hm : Maximal f x a b) (ha : ∀ i, AnalyticAt ℂ (f i) x)
    (i : ι) (v : CPhase) :
    ‖fderiv ℂ (f i) x v‖ ≤ 2 * ‖fderiv ℂ (packed (f a) (f b)) x v‖ := by
  let w := fderiv ℂ (packed (f a) (f b)) x v
  have ha₁ : ‖fderiv ℂ (f a) x v‖ ≤ ‖w‖ := by
    unfold w
    rw [(packed_deriv (ha a) (ha b)).fderiv]
    exact norm_le_pi_norm (ContinuousLinearMap.pi ![fderiv ℂ (f a) x,fderiv ℂ (f b) x] v) 0
  have hb₁ : ‖fderiv ℂ (f b) x v‖ ≤ ‖w‖ := by
    unfold w
    rw [(packed_deriv (ha a) (ha b)).fderiv]
    exact norm_le_pi_norm (ContinuousLinearMap.pi ![fderiv ℂ (f a) x,fderiv ℂ (f b) x] v) 1
  apply le_of_mul_le_mul_left _ hm.pos
  rw [← norm_mul,cramer,two_mul,mul_add]
  apply le_trans (norm_add_le _ _)
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul (hm.le i b) ha₁ (norm_nonneg _) hm.pos.le)
    (mul_le_mul (hm.le a i) hb₁ (norm_nonneg _) hm.pos.le)

theorem Maximal.inverse (hm : Maximal f x a b) (ha : ∀ i, AnalyticAt ℂ (f i) x)
    (hz : ∀ i, f i x = 0) :
    ∃ g : CPhase → CPhase, AnalyticAt ℂ g 0 ∧ g 0 = x ∧
      (∀ᶠ y in 𝓝 0, packed (f a) (f b) (g y) = y) ∧
      ∀ᶠ y in 𝓝 0, ∀ i, ‖f i (g y)‖ ≤ 3 * ‖y‖ := by
  let F := packed (f a) (f b)
  have he : F x = 0 := by ext i; fin_cases i <;> simp [F,packed,hz]
  have hi : (fderiv ℂ F x).IsInvertible := by
    rw [regular_iff,jac_det (ha a) (ha b)]
    exact norm_pos_iff.mp hm.pos
  have hf : AnalyticAt ℂ F x := packed_analytic (ha a) (ha b)
  have hu := analytic_inverse hf hi
  rw [he] at hu
  obtain ⟨g,hg,hgx,_,hfg⟩ := hu
  refine ⟨g,hg,hgx,hfg,eventually_all.mpr fun i => ?_⟩
  have hc : F ∘ g =ᶠ[𝓝 0] id := hfg
  have hd := hc.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ (by rw [hgx]; exact hf.differentiableAt) hg.differentiableAt,hgx,
    fderiv_id] at hd
  have hl : DifferentiableAt ℂ (f i) (g 0) := by rw [hgx]; exact (ha i).differentiableAt
  have ho := (hl.comp 0 hg.differentiableAt).hasFDerivAt.isLittleO.bound one_pos
  filter_upwards [ho] with y hy
  rw [fderiv_comp _ hl hg.differentiableAt,Function.comp_apply,Function.comp_apply,hgx,hz,
    sub_zero,sub_zero,one_mul,ContinuousLinearMap.comp_apply] at hy
  have hk := hm.derivative ha i (fderiv ℂ g 0 y)
  have ht : fderiv ℂ (packed (f a) (f b)) x (fderiv ℂ g 0 y) = y := DFunLike.congr_fun hd y
  rw [ht] at hk
  linarith [norm_le_norm_sub_add (f i (g y)) (fderiv ℂ (f i) x (fderiv ℂ g 0 y))]

end K3HermanRings.Monotonicity
end
