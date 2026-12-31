module

public import K3HermanRings.Phase.Wind
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.Tactic

/-!
# The biannulus and its holomorphic covering

Widths in the manuscript are in radians. The strip used for the
iteration has width in turns.
-/

@[expose] public noncomputable section

namespace K3HermanRings

open Set Filter
open scoped Topology Real

def annuli (r : ℝ) := {u : CPhase | ∀ i, Real.exp (-r) < ‖u i‖ ∧ ‖u i‖ < Real.exp r}
def core := {u : CPhase | ∀ i, ‖u i‖ = 1}
def Nonvanishing (u : CPhase) := ∀ i, u i ≠ 0

theorem annuli_open (r : ℝ) : IsOpen (annuli r) := by
  simp only [annuli, ofPred_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  exact (isOpen_lt continuous_const (continuous_apply i).norm).inter
    (isOpen_lt (continuous_apply i).norm continuous_const)

theorem norm_circleExp (x : ℂ) : ‖circleExp x‖ = Real.exp (-(2 * π * x.im)) := by
  rw [circleExp,Complex.norm_exp]
  congr 1
  simp
  ring

@[simp] theorem norm_circleExp_real (x : ℝ) : ‖circleExp x‖ = 1 := by simp [norm_circleExp]

theorem wind_iff (z : CPhase) (r : ℝ) : wind z ∈ annuli (2 * π * r) ↔ z ∈ Strip r := by
  refine forall_congr' fun i => ?_
  simp only [wind,norm_circleExp,Real.exp_lt_exp,abs_lt]
  have hp : 0 < 2 * π := by positivity
  rw [neg_lt_neg_iff,mul_lt_mul_iff_right₀ hp,neg_lt,← mul_neg,mul_lt_mul_iff_right₀ hp,
    and_comm]

@[simp] theorem wind_nonvanishing (z : CPhase) : Nonvanishing (wind z) := fun _ => circleExp_ne _

theorem wind_core (x : Phase) : wind (cpx x) ∈ core := fun _ => norm_circleExp_real _

theorem wind_core_iff (z : CPhase) : wind z ∈ core ↔ cpx (real z) = z := by
  simp only [core,mem_ofPred_eq,wind,norm_circleExp,Real.exp_eq_one_iff,neg_eq_zero,
    mul_eq_zero,Real.pi_ne_zero,OfNat.ofNat_ne_zero,or_self,false_or,funext_iff,cpx,real]
  exact forall_congr' fun i => by
    rw [Complex.ext_iff]
    simp [eq_comm]

theorem turn_const_ne : (2:ℂ) * π * Complex.I ≠ 0 := by
  have hn : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact mul_ne_zero (mul_ne_zero (by norm_num) hn) Complex.I_ne_zero

def logarithm (u : CPhase) : CPhase := fun i => Complex.log (u i) / (2 * π * Complex.I)

theorem wind_log {u : CPhase} (h : Nonvanishing u) : wind (logarithm u) = u := by
  funext i
  rw [wind,circleExp,logarithm,div_mul_cancel₀ _ turn_const_ne,Complex.exp_log (h i)]

theorem annuli_nonvanishing {r : ℝ} {u : CPhase} (h : u ∈ annuli r) : Nonvanishing u :=
  fun i => norm_pos_iff.mp ((Real.exp_pos _).trans (h i).1)

theorem annuli_image (r : ℝ) : wind '' Strip r = annuli (2 * π * r) := by
  ext u
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (wind_iff z r).mpr hz
  · intro h
    have he := wind_log (annuli_nonvanishing h)
    exact ⟨_,(wind_iff _ _).mp (he.symm ▸ h),he⟩

theorem core_image : Set.range (wind ∘ cpx) = core := by
  ext u
  constructor
  · rintro ⟨x,rfl⟩
    exact wind_core x
  · intro h
    have hn : Nonvanishing u := fun i => norm_ne_zero_iff.mp ((h i).trans_ne one_ne_zero)
    have he := wind_log hn
    have hr := (wind_core_iff _).mp (he.symm ▸ h : wind (logarithm u) ∈ core)
    exact ⟨real (logarithm u),by rw [Function.comp_apply,hr,he]⟩

theorem core_sub {r : ℝ} (hr : 0 < r) : core ⊆ annuli r := by
  intro u hu i
  rw [hu i]
  exact ⟨Real.exp_lt_one_iff.mpr (neg_neg_of_pos hr),Real.one_lt_exp_iff.mpr hr⟩

theorem nonvanishing_nhds {u : CPhase} (h : Nonvanishing u) : ∀ᶠ w in 𝓝 u, Nonvanishing w :=
  eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually_ne (h i)

def localLog (z u : CPhase) := z + logarithm (u / wind z)

@[simp] theorem localLog_self (z : CPhase) : localLog z (wind z) = z := by
  ext i; simp [localLog,logarithm,wind]

theorem wind_localLog (z : CPhase) {u : CPhase} (hu : Nonvanishing u) :
    wind (localLog z u) = u := by
  have h : Nonvanishing (u / wind z) := fun i => div_ne_zero (hu i) (circleExp_ne _)
  rw [localLog,wind_add,wind_log h]
  funext i
  exact mul_div_cancel₀ _ (circleExp_ne _)

theorem localLog_diff (z : CPhase) : DifferentiableAt ℂ (localLog z) (wind z) := by
  refine (differentiableAt_const z).add (g := fun u => logarithm (u / wind z)) ?_
  apply differentiableAt_pi.mpr
  intro i
  have hd : DifferentiableAt ℂ (fun u : CPhase => u i / wind z i) (wind z) := by fun_prop
  have he : wind z i / wind z i ∈ Complex.slitPlane := by
    rw [div_self (wind_nonvanishing z i)]
    exact Complex.one_mem_slitPlane
  change DifferentiableAt ℂ (fun u : CPhase => Complex.log (u i / wind z i) / (2 * π * Complex.I)) _
  have h := hd.clog he
  simp only [div_eq_mul_inv] at h ⊢
  exact h.mul_const _

@[fun_prop] theorem wind_diff : Differentiable ℂ wind := by
  apply differentiable_pi.mpr
  intro i
  unfold wind circleExp
  fun_prop

theorem wind_open_at (z : CPhase) : map wind (𝓝 z) = 𝓝 (wind z) := by
  refine le_antisymm (wind_cont.tendsto _) (le_map_of_right_inverse (mba := localLog z) ?_ ?_)
  · filter_upwards [nonvanishing_nhds (wind_nonvanishing z)] with u hu
    exact wind_localLog z hu
  · simpa only [localLog_self] using (localLog_diff z).continuousAt.tendsto

end K3HermanRings
end
