module

public import K3HermanRings.Intersection.Localization
import Mathlib.Tactic

/-!
# Exact forms pair to zero

The integration by parts is against the Fubini–Study area coefficient
of an arbitrary holomorphic pencil. Critical points need no exception.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Intersection

open Set Projective Geometry Filter Metric Penteract Volume MeasureTheory Calculus TauCeti
open scoped Topology

variable {s : Param} (h : Good s) {F G : Surface s → ℝ} (P : Pencil s)

theorem lap_add {φ ψ : Potential} {x} (hf : ContDiffAt ℝ 2 φ x) (hg : ContDiffAt ℝ 2 ψ x)
    (v : CPhase) : lap (φ + ψ) x v = lap φ x v + lap ψ x v := by
  rw [lap,lap,lap,leviForm_add hf hg]
  rfl

theorem lap_sub {φ ψ : Potential} {x} (hf : ContDiffAt ℝ 2 φ x) (hg : ContDiffAt ℝ 2 ψ x)
    (v : CPhase) : lap (φ - ψ) x v = lap φ x v - lap ψ x v := by
  rw [lap,lap,lap,sub_eq_add_neg,leviForm_add (g := -ψ) hf hg.neg,leviForm_neg]
  rfl

theorem lap_const (c : ℝ) (x v : CPhase) : lap (fun _ => c) x v = 0 := by
  simp only [lap,leviForm_const]
  rfl

theorem lap_smul (c : ℝ) (φ : Potential) (x v : CPhase) :
    lap (c • φ) x v = c * lap φ x v := by
  rw [lap,lap,leviForm_smul]
  simp [Complex.real_smul]

theorem exact_add (hf : Smooth F) (hg : Smooth G) :
    Form.pair h (ddc (hf.add hg)) P =
      Form.pair h (ddc hf) P + Form.pair h (ddc hg) P := by
  rw [Form.pair,Form.pair,Form.pair,
    ← integral_add (Form.integrable h (ddc hf) P) (Form.integrable h (ddc hg) P)]
  apply integral_congr_ae
  filter_upwards with p
  obtain ⟨U,j,x,hx,hj,rfl⟩ := atlas h p
  apply mul_left_cancel₀ (sq_pos h hj hx).ne'
  have hi := digit_ne (P (j x))
  rw [mul_add,Form.product h _ P hj hx hi,Form.product h _ P hj hx hi,
    Form.product h _ P hj hx hi,← mul_add]
  exact congrArg _ (lap_add (hf hj hx) (hg hj hx) _)

theorem exact_outside (hf : Smooth F) {K : Set (Surface s)}
    (hc : IsClosed K) (hz : ∀ p ∉ K, F p = 0) (p : Surface s) (hp : p ∉ K) :
    Form.coeff h (ddc hf) P p = 0 := by
  obtain ⟨U,j,x,hx,hj,rfl⟩ := atlas h p
  apply mul_left_cancel₀ (sq_pos h hj hx).ne'
  rw [Form.product h _ P hj hx (digit_ne _),mul_zero]
  have he : F ∘ j =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [(hj.analytic _ hx).cont.tendsto.eventually
      (hc.isOpen_compl.eventually_mem hp)] with y hy
    exact hz _ hy
  simp [ddc,lap,leviForm_congr_of_eventuallyEq he,leviForm_const]

theorem exact_local (hf : Smooth F) {K U : Set CPhase} {j : CPhase → Surface s} {i : Digit}
    (hk : IsCompact K) (hj : Chart U j) (hs : K ⊆ U)
    (hi : ∀ x ∈ K, (P (j x)).rep i ≠ 0) (hz : ∀ p ∉ j '' K, F p = 0) :
    Form.pair h (ddc hf) P = 0 := by
  have hc := (hk.image_of_continuousOn (hj.continuousOn.mono hs)).isClosed
  rw [Form.pair,← setIntegral_eq_integral_of_forall_compl_eq_zero (exact_outside h P hf hc hz),
    Form.local_integral h _ P hj hk.measurableSet hs hi]
  refine exact_integral (g := P.localFun j i) (F := F ∘ j) cd_density hk hj.domain hs
    (fun x hx => P.hol (hj.analytic _ (hs hx)) (hi x hx)) (fun _ hx => hf hj (hs hx)) ?_
  intro x hx
  apply hz
  rintro ⟨y,hy,he⟩
  exact hx.2 (hj.inj (hs hy) hx.1 he ▸ hy)

theorem exact_zero (hf : Smooth F) : Form.pair h (ddc hf) P = 0 := by
  refine localize h (fun {_} hg => Form.pair h (ddc hg) P = 0) ?_ ?_ ?_ hf
  · have he := exact_outside h P (Smooth.const 0) isClosed_empty (fun _ _ => rfl)
    rw [Form.pair,show Form.coeff h (ddc (Smooth.const 0)) P = 0 from funext
      fun p => he p (notMem_empty _)]
    simp
  · intro F G hF hG hf hg
    rw [exact_add h P hF hG,hf,hg,add_zero]
  · intro p
    obtain ⟨U,j,x,hx,hj,rfl⟩ := atlas h p
    have hi := digit_ne (P (j x))
    obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem (hj.domain.mem_nhds hx)
      (((P.cont h).continuousAt.comp (hj.analytic _ hx).cont).preimage_mem_nhds
        (Projective.nonvanishing hi)))
    refine ⟨j '' closedBall x r,?_,?_⟩
    · rw [← hj.map_nhds hx]
      exact image_mem_map (closedBall_mem_nhds _ hr)
    · intro F hF hz
      exact exact_local h P hF (isCompact_closedBall x r) hj (hb.trans inter_subset_left)
        (fun _ hy => (hb hy).2) hz

end K3HermanRings.Intersection
end
