module

public import K3HermanRings.Intersection.Pencil
import Mathlib.Tactic

/-!
# Diagonal evaluations of real (1,1)-forms

Only diagonal values are needed for the pairing with a pencil. We
record their homogeneity and the change of coordinates rule.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Intersection

open Filter Set Projective Calculus TauCeti Complex ComplexConjugate
open scoped Topology ContDiff

variable {s : Param} {U V : Set CPhase} {j k : CPhase → Surface s}
  {x y : CPhase} {F G : Surface s → ℝ}

def Smooth (F : Surface s → ℝ) := ∀ ⦃U j⦄, Chart U j →
  ∀ ⦃x⦄, x ∈ U → ContDiffAt ℝ 2 (F ∘ j) x

theorem Smooth.add (hf : Smooth F) (hg : Smooth G) : Smooth (F+G) :=
  fun _ _ hj _ hx => (hf hj hx).add (hg hj hx)

theorem Smooth.sub (hf : Smooth F) (hg : Smooth G) : Smooth (F-G) :=
  fun _ _ hj _ hx => (hf hj hx).sub (hg hj hx)

theorem Smooth.mul (hf : Smooth F) (hg : Smooth G) : Smooth (F*G) :=
  fun _ _ hj _ hx => (hf hj hx).mul (hg hj hx)

theorem Smooth.const (c : ℝ) : Smooth (fun _ : Surface s => c) :=
  fun _ _ _ _ _ => contDiffAt_const

theorem Smooth.pre {t : Param} {A : Surface t ≃ₜ Surface s} (hf : Smooth F)
    (hA : RegularMap A) (hi : RegularMap A.symm) : Smooth (F ∘ A) :=
  fun _ _ hj _ hx => hf (hj.post A hA hi) hx

theorem Smooth.cont (hf : Smooth F) (h : Penteract.Good s) : Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro q
  obtain ⟨D,k,u,hu,hk,rfl⟩ := Geometry.atlas h q
  rw [ContinuousAt,← hk.map_nhds hu,tendsto_map'_iff]
  exact (hf hk hu).continuousAt

structure Form (s : Param) where
  val : (CPhase → Surface s) → CPhase → CPhase → ℝ
  scale : ∀ ⦃U j⦄, Chart U j → ∀ ⦃x⦄, x ∈ U → ∀ (a : ℂ) v, val j x (a • v) = ‖a‖^2 * val j x v
  cont : ∀ ⦃U j⦄, Chart U j → ∀ ⦃x⦄, x ∈ U → ∀ ⦃v : CPhase → CPhase⦄, ContinuousAt v x →
    ContinuousAt (fun z => val j z (v z)) x
  pull : ∀ ⦃U V j k x y⦄, Chart U j → Chart V k → x ∈ U → y ∈ V →
    ∀ ⦃r : CPhase → CPhase⦄, AnalyticAt ℂ r y → r y = x → k =ᶠ[𝓝 y] j ∘ r →
    ∀ v, val k y v = val j x (fderiv ℂ r y v)

theorem lap_scale (φ : Potential) (x v : CPhase) (a : ℂ) :
    lap φ x (a • v) = ‖a‖^2 * lap φ x v := by
  have he : leviForm φ x (a • v) (a • v) = (‖a‖^2 : ℝ) * leviForm φ x v v := by
    rw [map_smul,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm,← mul_assoc]
    simp [Complex.conj_mul']
  simp only [lap,he,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]

theorem lap_cont {φ : Potential} (h : ContDiffAt ℝ 2 φ x) {v : CPhase → CPhase}
    (hv : ContinuousAt v x) : ContinuousAt (fun y => lap φ y (v y)) x := by
  have hc := (h.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero
  have hi := (continuousAt_const (y := I)).smul hv
  simp only [lap,re_leviForm_apply]
  exact (((hc.clm_apply hv).clm_apply hv).add
    ((hc.clm_apply hi).clm_apply hi)).div_const _

def ddc (hf : Smooth F) : Form s where
  val j := lap (F ∘ j)
  scale := fun _ _ _ _ _ a v => lap_scale _ _ v a
  cont := fun _ _ hj _ hx _ => lap_cont (hf hj hx)
  pull := by
    intro U V j k x y hj _ hx _ r hr he hk v
    subst x
    have he' : F ∘ k =ᶠ[𝓝 y] (F ∘ j) ∘ r := hk.mono fun _ hw => congrArg F hw
    rw [lap,lap,leviForm_congr_of_eventuallyEq he',
      leviForm_comp_apply (hf hj hx) hr.contDiffAt]

namespace Pencil

variable (f : Pencil s)

def localFun (f : Pencil s) (j : CPhase → Surface s) (i : Digit) := affine i ∘ (f ∘ j)
def phi (f : Pencil s) (j : CPhase → Surface s) (i : Digit) := fs ∘ f.localFun j i
def index (f : Pencil s) (j : CPhase → Surface s) (x : CPhase) := digit (f (j x))
def normSq (f : Pencil s) (j : CPhase → Surface s) (x v : CPhase) :=
  lap (f.phi j (f.index j x)) x v

theorem norm_local (hj : HolAt j x) {i} (hi : (f (j x)).rep i ≠ 0) (v : CPhase) :
    f.normSq j x v = lap (f.phi j i) x v := by
  obtain ⟨G,hG⟩ := f.lift hj
  rw [normSq,index,lap,lap,phi,phi,localFun,localFun,
    ← hG.potential hi,← hG.potential (digit_ne (f (j x)))]

theorem norm_eq (hj : HolAt j x) {i} (hi : (f (j x)).rep i ≠ 0) (v : CPhase) :
    f.normSq j x v = density (f.localFun j i x) * ‖fderiv ℂ (f.localFun j i) x v‖^2 :=
  (f.norm_local hj hi v).trans (lap_fs (f.hol hj hi) v)

theorem phi_cd (hj : HolAt j x) {i} (hi : (f (j x)).rep i ≠ 0) :
    ContDiffAt ℝ 2 (f.phi j i) x :=
  cd_fs.contDiffAt.comp x ((f.hol hj hi).contDiffAt.restrict_scalars ℝ)

def form (f : Pencil s) : Form s where
  val := f.normSq
  scale := fun _ _ _ _ _ a v => lap_scale _ _ v a
  cont := by
    intro U j hj x hx v hv
    have hi := digit_ne (f (j x))
    apply (lap_cont (f.phi_cd (hj.analytic _ hx) hi) hv).congr_of_eventuallyEq
    filter_upwards [hj.domain.eventually_mem hx,
      (f.lift (hj.analytic _ hx)).choose_spec.cont.tendsto.eventually (nonvanishing hi)]
      with z hz hz'
    exact f.norm_local (hj.analytic _ hz) hz' _
  pull := by
    intro U V j k x y hj hk hx hy r hr he ht v
    subst x
    have hi := digit_ne (f (j (r y)))
    have hh : (f (k y)).rep (digit (f (j (r y)))) ≠ 0 := by
      rw [ht.eq_of_nhds]
      exact hi
    have he' : f.phi k (digit (f (j (r y)))) =ᶠ[𝓝 y] f.phi j (digit (f (j (r y)))) ∘ r :=
      ht.mono fun _ hw => congrArg (fun p => fs (affine _ (f p))) hw
    rw [f.norm_local (hk.analytic _ hy) hh,f.norm_local (hj.analytic _ hx) hi,
      lap,lap,leviForm_congr_of_eventuallyEq he',
      leviForm_comp_apply (f.phi_cd (hj.analytic _ hx) hi) hr.contDiffAt]

end Pencil
end K3HermanRings.Intersection
end
