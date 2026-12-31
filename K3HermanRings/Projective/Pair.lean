module

public import K3HermanRings.Projective.Topology
import Mathlib.Tactic

/-! # Pairs of lines and local lifts -/

@[expose] public noncomputable section

namespace K3HermanRings.Projective

open Filter
open scoped Topology

def Valid (v : VPair) := ∀ i, v i ≠ 0
def rep (x : PPair) : VPair := fun i => (x i).rep
def proj (v : VPair) : PPair := fun i => point (v i)

variable {v w : VPair} {p : PPair}

theorem valid_rep (p : PPair) : Valid (rep p) := fun i => (p i).rep_ne_zero

@[simp] theorem proj_rep (p : PPair) : proj (rep p) = p := funext fun _ => point_rep _

theorem proj_eq (hv : Valid v) (hw : Valid w) :
    proj v = proj w ↔ ∀ i, det (v i) (w i) = 0 :=
  funext_iff.trans (forall_congr' fun i => point_eq (hv i) (hw i))

theorem proj_cont (h : Valid v) : ContinuousAt proj v :=
  continuousAt_pi.mpr fun i => (point_cont (h i)).comp (f := fun w : VPair => w i) (continuous_apply i).continuousAt

theorem Valid.eventually (h : Valid v) : ∀ᶠ u in 𝓝 v, Valid u :=
  eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually_ne (h i)

theorem Valid.star (h : Valid v) : Valid (star v) :=
  fun i => star_ne_zero.mpr (h i)

theorem scale_rep (hv : Valid v) (hp : proj v = p) :
    ∃ a : Vec, (∀ i, a i ≠ 0) ∧ rep p = fun i => a i • v i := by
  choose a ha he using fun i => represents (hv i) (congrFun hp i)
  exact ⟨a,ha,funext he⟩

def normalize (j : Digit → Digit) (p : PPair) : VPair := fun i => normRep (j i) (p i)

theorem local_lift (p : PPair) :
    ∃ f : PPair → VPair, ContinuousAt f p ∧ ∀ᶠ q in 𝓝 p, Valid (f q) ∧ proj (f q) = q := by
  choose j hj using fun i => Function.ne_iff.mp ((p i).rep_ne_zero)
  refine ⟨normalize j,continuousAt_pi.mpr (fun i =>
    (normRep_cont (hj i)).comp (f := fun q : PPair => q i) (continuous_apply i).continuousAt),?_⟩
  have hn : ∀ᶠ q in 𝓝 p, ∀ i, (q i).rep (j i) ≠ 0 :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt.tendsto.eventually
      (nonvanishing (hj i))
  filter_upwards [hn] with q hq
  exact ⟨fun i => smul_ne_zero (inv_ne_zero (hq i)) ((q i).rep_ne_zero),
    funext fun i => normRep_eq (hq i)⟩

def conjugate (x : PLine) := point (star x.rep)

theorem conjugate_point {u : Vec} (hu : u ≠ 0) :
    conjugate (point u) = point (star u) := by
  obtain ⟨a,ha,h⟩ := represents hu rfl
  rw [conjugate,h,star_smul,point_smul (star_ne_zero.mpr ha) (star_ne_zero.mpr hu)]

@[simp] theorem conjugate_conjugate (x : PLine) : conjugate (conjugate x) = x := by
  unfold conjugate
  change conjugate (point _) = _
  rw [conjugate_point (star_ne_zero.mpr x.rep_ne_zero),star_star,point_rep]

@[fun_prop] theorem conjugate_cont : Continuous conjugate := by
  rw [Projectivization.continuous_iff]
  have he : conjugate ∘ (Projectivization.mk' ℂ : Nonzero → PLine) =
      fun v : Nonzero => Projectivization.mk ℂ (star v.val) (star_ne_zero.mpr v.property) := by
    funext v
    have h := conjugate_point v.property
    rw [point_of_ne v.property, point_of_ne (star_ne_zero.mpr v.property)] at h
    exact h
  rw [he]
  exact Projectivization.continuous_mk continuous_subtypeVal.star _

def conjPair (p : PPair) : PPair := fun i => conjugate (p i)

theorem conjPair_proj (h : Valid v) : conjPair (proj v) = proj (star v) :=
  funext fun i => conjugate_point (h i)

@[simp] theorem conjPair_conjPair (p : PPair) : conjPair (conjPair p) = p :=
  funext fun _ => conjugate_conjugate _

@[fun_prop] theorem conjPair_cont : Continuous conjPair :=
  continuous_pi fun i => conjugate_cont.comp (continuous_apply i)

end K3HermanRings.Projective
end
