module

public import K3HermanRings.Graph.Pair
import Mathlib.Tactic

/-!
# The return map on the first sheet

Holding (x,z) fixed and moving to (y,w) on sheet zero subtracts a
small displacement. Solving at (y,w) on sheet one adds the other
displacement. This calculation fixes the sign of the rotation.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Graph

open Filter Metric Model
open scoped Topology

structure Family where
  a : Phase
  v : Param
  left : Charts
  right : Charts
  ε : ℝ

namespace Family

def other (S : Family) (p : Params) (x : CPhase) := x - value S.left.low p x

def perturb (S : Family) (p : Params) (x : CPhase) :=
  value S.right.high p (S.other p x) - value S.left.low p x - cpx S.a

structure Ready (S : Family) (p : Params) : Prop where
  ht : p.2 ∈ window
  small : S.ε < 1/4
  separate : ∀ u ∈ ball (0 : CPhase) S.ε, ∀ w ∈ ball (cpx S.a) S.ε, wind u ≠ wind w
  xz : PairAt S.v .xz S.a S.ε S.left p
  yw : PairAt S.v .yw S.a S.ε S.right p

variable {S : Family} {p : Params} {z : CPhase}

theorem Ready.small_low (h : S.Ready p) (hz : z ∈ Strip 2) :
    ‖value S.left.low p z‖ ≤ 1/4 := by
  have hh := h.xz.near_lo z hz
  rw [mem_ball,dist_zero_right] at hh
  exact (hh.trans h.small).le

theorem Ready.other_mem (h : S.Ready p) (hz : z ∈ Strip 1) :
    S.other p z ∈ Strip 2 := by
  rw [other,sub_eq_add_neg]
  apply strip_add (δ := 1/4) hz _ (by norm_num)
  rw [norm_neg]
  exact h.small_low (strip_mono (by norm_num : (1:ℝ) ≤ 2) hz)

theorem Ready.other_diff (h : S.Ready p) :
    DifferentiableOn ℂ (S.other p) (Strip 2) :=
  differentiableOn_id.sub h.xz.lo.regular.hol

theorem Ready.other_star (h : S.Ready p) (hz : z ∈ Strip 2) :
    S.other p (star z) = star (S.other p z) := by
  rw [other,h.xz.lo.real z hz,other,star_sub]

theorem Ready.other_turn (h : S.Ready p) (hz : z ∈ Strip 2) (k : Mode) :
    S.other p (z + turn k) = S.other p z + turn k := by
  rw [other,h.xz.lo.regular.turn_eq hz,other,sub_add_eq_add_sub]

theorem Ready.slice (h : S.Ready p) : Slice 1 S.perturb p := by
  have hl := h.xz.lo.mono (by norm_num : (1:ℝ) ≤ 2)
  have hh := h.yw.hi
  have hsub := strip_mono (by norm_num : (1:ℝ) ≤ 2)
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · have hd := hh.regular.hol.comp (h.other_diff.mono hsub) (fun _ hz => h.other_mem hz)
    exact (hd.sub hl.regular.hol).sub_const _
  · intro i z hz
    have he : S.other p (z + Pi.single i 1) = S.other p z + Pi.single i 1 := by
      rw [other,hl.regular.per _ _ hz,other,sub_add_eq_add_sub]
    rw [perturb,he,hh.regular.per _ _ (h.other_mem hz),hl.regular.per _ _ hz,perturb]
  · intro z hz
    rw [perturb,h.other_star (hsub hz), hh.real _ (h.other_mem hz),hl.real z hz,perturb,
      star_sub,star_sub,star_cpx]
  · intro z hz
    have hd : ContinuousAt (fun w : Params × CPhase => (w.1,S.other w.1 w.2)) (p,z) :=
      continuousAt_fst.prodMk_nhds (continuousAt_snd.sub (hl.joint z hz))
    exact (((hh.joint _ (h.other_mem hz)).comp_of_eq hd rfl).sub (hl.joint z hz)).sub
      continuousAt_const

theorem perturb_center {b : Phase} (hL : AtCenter S.left b) (hR : AtCenter S.right b)
    (hz : z ∈ Strip 1) : S.perturb (0,b) z = cpx (b - S.a) := by
  have hz' := strip_mono (by norm_num : (1:ℝ) ≤ 2) hz
  rw [perturb,other,(hL _ hz').1,sub_zero,sub_zero,(hR _ hz').2,cpx_sub]

theorem prepare_graphs (v : Param) {a : Phase} (ha : a ∈ window) :
    ∃ S : Family, S.v = v ∧ S.a = a ∧
      (∀ᶠ p in 𝓝 ((0:ℝ),a), S.Ready p) ∧
      ∀ᶠ b in 𝓝 a, AtCenter S.left b ∧ AtCenter S.right b := by
  have hn : ∀ᶠ w : CPhase × CPhase in 𝓝 (0,cpx a), wind w.1 ≠ wind w.2 :=
    (isOpen_ne_fun (wind_cont.comp continuous_fst) (wind_cont.comp continuous_snd)).eventually_mem
      (central_distinct ha)
  obtain ⟨R,hR,h⟩ := Metric.mem_nhds_iff.mp hn
  let ε := min R (1/8)
  have he : 0 < ε := lt_min hR (by norm_num)
  obtain ⟨L,hl,hL⟩ := charts v .xz ha he
  obtain ⟨H,hh,hH⟩ := charts v .yw ha he
  refine ⟨⟨a,v,L,H,ε⟩,rfl,rfl,?_,?_⟩
  · have hw : ∀ᶠ p : Params in 𝓝 (0,a), p.2 ∈ window :=
      continuousAt_snd.preimage_mem_nhds (window_open.mem_nhds ha)
    filter_upwards [hl,hh,hw] with p h₁ h₂ hp
    refine ⟨hp,(min_le_right _ _).trans_lt (by norm_num),?_,h₁,h₂⟩
    intro u hu w hw
    apply h (a := (u,w))
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨(mem_ball.mp hu).trans_le (min_le_left _ _),
      (mem_ball.mp hw).trans_le (min_le_left _ _)⟩
  · exact hL.and hH

theorem prepare (v : Param) {a : Phase} (ha : a ∈ window) :
    ∃ S : Family, S.v = v ∧ S.a = a ∧
      (∀ᶠ p in 𝓝 ((0:ℝ),a), S.Ready p) ∧
      ∀ᶠ b in 𝓝 a, ∀ z ∈ Strip 1, S.perturb (0,b) z = cpx (b-a) := by
  obtain ⟨S,hv,rfl,hR,hC⟩ := prepare_graphs v ha
  exact ⟨S,hv,rfl,hR,hC.mono fun _ h _ hz => perturb_center h.1 h.2 hz⟩

end Family

end K3HermanRings.Graph
end
