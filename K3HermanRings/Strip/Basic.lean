module

public import K3HermanRings.Phase.Basic
public import KAM.Strip.FourierSeriesVector
public import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Tactic

/-!
# Holomorphic data on a shrinking strip

We keep the bound as a pointwise inequality. All restrictions below
concern open strips. No extension to the boundary is implicit.
-/

@[expose] public noncomputable section

namespace K3HermanRings

open Set KAM

abbrev Strip := complexStrip 2
abbrev Field2 := CPhase → CPhase
abbrev End2 := CPhase →L[ℂ] CPhase

variable {r s δ A : ℝ} {z : CPhase}

theorem strip_open (r : ℝ) : IsOpen (Strip r) := isOpen_complexStrip _ _

theorem strip_mono (h : r ≤ s) : Strip r ⊆ Strip s := fun _ hz i => (hz i).trans_le h

theorem cpx_mem (hr : 0 < r) (a : Phase) : cpx a ∈ Strip r := ofReal_mem_complexStrip hr a

theorem strip_rot (hz : z ∈ Strip r) (a : Phase) : z + cpx a ∈ Strip r :=
  add_mem_complexStrip_of_im_eq_zero hz (fun _ => rfl)

theorem strip_period (hz : z ∈ Strip r) (i : Fin 2) : z + Pi.single i 1 ∈ Strip r :=
  add_mem_complexStrip_of_im_eq_zero hz (by intro j; simp [Pi.single_apply]; split <;> simp)

theorem strip_star (hz : z ∈ Strip r) : star z ∈ Strip r := fun i => by
  simpa [Complex.star_def] using hz i

theorem strip_add {w : CPhase} (hz : z ∈ Strip r) (hw : ‖w‖ ≤ δ)
    (hs : r + δ ≤ s) : z + w ∈ Strip s :=
  closedBall_subset_complexStrip (strip_mono (by linarith : r ≤ s - δ) hz)
    (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw)

@[simp] theorem star_cpx (a : Phase) : star (cpx a) = cpx a := by
  ext i; simp [cpx]

theorem real_iff (z : CPhase) : star z = z ↔ cpx (real z) = z := by
  constructor
  · intro h
    funext i
    exact Complex.conj_eq_iff_re.mp (congrFun h i)
  · intro h
    exact h ▸ (star_cpx (real z))

variable {E : Type*} [NormedAddCommGroup E] {f g : CPhase → E}

def Bound (r : ℝ) (f : CPhase → E) (A : ℝ) : Prop := ∀ z ∈ Strip r, ‖f z‖ ≤ A

theorem Bound.mono (h : Bound r f A) (hrs : s ≤ r) : Bound s f A :=
  fun z hz => h z (strip_mono hrs hz)

theorem Bound.weaken (h : Bound r f A) {B : ℝ} (hB : A ≤ B) : Bound r f B :=
  fun z hz => (h z hz).trans hB

theorem Bound.nonneg (h : Bound r f A) (hr : 0 < r) : 0 ≤ A :=
  (norm_nonneg _).trans (h _ (cpx_mem hr 0))

theorem Bound.add {B : ℝ} (hf : Bound r f A) (hg : Bound r g B) : Bound r (f + g) (A+B) :=
  fun z hz => (norm_add_le _ _).trans (add_le_add (hf z hz) (hg z hz))

variable [NormedSpace ℂ E]

structure Regular (r : ℝ) (f : CPhase → E) : Prop where
  hol : DifferentiableOn ℂ f (Strip r)
  per : ∀ i : Fin 2, ∀ z ∈ Strip r, f (z + Pi.single i 1) = f z

theorem Regular.atPoint (h : Regular r f) (hz : z ∈ Strip r) : DifferentiableAt ℂ f z :=
  h.hol.differentiableAt ((strip_open _).mem_nhds hz)

theorem Regular.mono (h : Regular r f) (hrs : s ≤ r) : Regular s f :=
  ⟨h.hol.mono (strip_mono hrs), fun i z hz => h.per i z (strip_mono hrs hz)⟩

theorem Regular.add (hf : Regular r f) (hg : Regular r g) : Regular r (f + g) :=
  ⟨hf.hol.add hg.hol, fun i z hz => by simp only [Pi.add_apply, hf.per i z hz, hg.per i z hz]⟩

theorem Regular.sub (hf : Regular r f) (hg : Regular r g) : Regular r (f - g) :=
  ⟨hf.hol.sub hg.hol, fun i z hz => by simp only [Pi.sub_apply, hf.per i z hz, hg.per i z hz]⟩

theorem Regular.translate (hf : Regular r f) (a : Phase) :
    Regular r (fun z => f (z + cpx a)) := by
  refine ⟨hf.hol.comp (differentiableOn_id.add_const _) (fun _ hz => strip_rot hz a), ?_⟩
  intro i z hz
  rw [add_right_comm]
  exact hf.per i _ (strip_rot hz a)

theorem Regular.cauchy (hf : Regular r f) (hA : Bound r f A) (hδ : 0 < δ)
    (hs : s + δ ≤ r) : Bound s (fderiv ℂ f) (A / δ) :=
  fun _ hz => norm_fderiv_le_of_mem_complexStrip hf.hol hA hδ
    (strip_mono (by linarith : s ≤ r - δ) hz)

theorem Regular.deriv [CompleteSpace E] [SecondCountableTopology E] (h : Regular r f) :
    Regular r (fderiv ℂ f) := by
  refine ⟨differentiableOn_fderiv_of_isOpen_pi (strip_open r) h.hol, ?_⟩
  intro i z hz
  have hd := (h.atPoint (strip_period hz i)).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℂ) z).add_const (Pi.single i (1 : ℂ)))
  have he : f =ᶠ[nhds z] (f ∘ fun w => w + Pi.single i 1) := by
    filter_upwards [(strip_open r).mem_nhds hz] with w hw
    exact (h.per i w hw).symm
  exact (hd.congr_of_eventuallyEq he).fderiv.symm

end K3HermanRings
end
