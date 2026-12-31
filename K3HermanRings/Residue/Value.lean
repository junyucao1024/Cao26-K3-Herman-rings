module

public import K3HermanRings.Residue.Overlap
import Mathlib.Tactic

/-!
# The residue two-form

The coefficient in a holomorphic parametrization is independent of
the ambient frames. This construction allows singular parametrizations
as well. The determinant rule for pullbacks holds at the level of germs.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Residue

open Projective Geometry Penteract Filter Set
open scoped Topology

variable {s : Param} {j k : CPhase → Surface s} {u v : CPhase} {F G : Frame}

def tangent (F : Frame) (j : CPhase → Surface s) (u : CPhase) : Column :=
  fderiv ℂ (F.readOn ∘ j) u

def InFrame (F : Frame) (j : CPhase → Surface s) (u : CPhase) (w : ℂ) :=
  HasValue (F.J s (F.readOn (j u))) (tangent F j u) F.wt w

theorem tangent_kernel (hj : HolAt j u) (hf : F.sees (j u).val) (a : Vec) :
    F.J s (F.readOn (j u)) (tangent F j u a) = 0 := by
  have he : F.sectionAt s ∘ (F.readOn ∘ j) =ᶠ[𝓝 u] (fun _ => 0) :=
    (hj.cont.tendsto.eventually (F.neighborhood hf)).mono fun _ h => F.zero h
  have hd := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp u (F.section_diff s _) (F.read_analytic hj hf).differentiableAt,
    fderiv_const_apply] at hd
  exact DFunLike.congr_fun hd a

theorem tangent_change (hj : HolAt j u) (hf : F.sees (j u).val) (hg : G.sees (j u).val) :
    tangent G j u = (fderiv ℂ (F.transition G) (F.readOn (j u))).comp (tangent F j u) := by
  have he : G.readOn ∘ j =ᶠ[𝓝 u] F.transition G ∘ (F.readOn ∘ j) :=
    (hj.cont.tendsto.eventually (F.neighborhood hf)).mono fun _ h => (Frame.read_change h).symm
  exact he.fderiv_eq.trans (fderiv_comp u (Frame.read_overlap hf hg).diff
    (F.read_analytic hj hf).differentiableAt)

theorem InFrame.change {w : ℂ} (hw : InFrame F j u w) (hj : HolAt j u)
    (hf : F.sees (j u).val) (hg : G.sees (j u).val) : InFrame G j u w := by
  have h := Frame.read_overlap hf hg
  have hh := h.normal (F.zero hf)
  rw [Frame.read_change hf] at hh
  exact HasValue.transport hw hh (tangent_change hj hf hg) h.weight h.det_ne

theorem some_frame (p : Surface s) : ∃ F : Frame, F.sees p.val := by
  obtain ⟨F,hF⟩ := Frame.frame_at p.val
  exact ⟨F,hF ▸ F.sees_param 0⟩

theorem exists_all (h : Good s) (hj : HolAt j u) :
    ∃ w, ∀ F : Frame, F.sees (j u).val → InFrame F j u w := by
  obtain ⟨F,hf⟩ := some_frame (j u)
  obtain ⟨w,hw⟩ := exists_value (F.full_rank h (F.zero hf)) (tangent_kernel hj hf) F.wt
  exact ⟨w,fun _ hg => InFrame.change hw hj hf hg⟩

open Classical in
def omega (j : CPhase → Surface s) (u : CPhase) : ℂ :=
  if h : ∃ w, ∀ F : Frame, F.sees (j u).val → InFrame F j u w then h.choose else 0

theorem omega_frame (h : Good s) (hj : HolAt j u) (hf : F.sees (j u).val) :
    InFrame F j u (omega j u) := by
  have hv := exists_all h hj
  rw [omega,dite_eq_left hv]
  exact hv.choose_spec F hf

theorem formula (h : Good s) (hj : HolAt j u) (hf : F.sees (j u).val) (L : Row) :
    omega j u * (L.prod (F.J s (F.readOn (j u)))).det = F.wt * (L.comp (tangent F j u)).det :=
  omega_frame h hj hf L

theorem pullback (h : Good s) (hj : HolAt j u) (hk : HolAt k v)
    {g : CPhase → CPhase} (hg : AnalyticAt ℂ g v) (hu : g v = u)
    (he : k =ᶠ[𝓝 v] j ∘ g) :
    omega k v = omega j u * (fderiv ℂ g v).det := by
  subst u
  obtain ⟨F,hf⟩ := some_frame (k v)
  have h₀ : k v = j (g v) := he.self_of_nhds
  have hf' : F.sees (j (g v)).val := by rwa [← h₀]
  have hw := HasValue.reparam (omega_frame h hj hf') (fderiv ℂ g v)
  have ht : tangent F k v = (tangent F j (g v)).comp (fderiv ℂ g v) :=
    (he.fun_comp F.readOn).fderiv_eq.trans
      (fderiv_comp v (F.read_analytic hj hf').differentiableAt hg.differentiableAt)
  rw [← ht,← h₀] at hw
  exact HasValue.unique (F.full_rank h (F.zero hf)) (omega_frame h hk hf) hw

end K3HermanRings.Residue
end
