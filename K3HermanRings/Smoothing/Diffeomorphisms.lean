module

public import K3HermanRings.Smoothing.Displacement
import Mathlib.Tactic

/-! # The graph solutions of the two projections are mutual inverses -/

@[expose] public noncomputable section

namespace K3HermanRings.Smoothing

open Projective Model Penteract Graph Deck Set Filter Metric
open scoped Topology Real



variable {S : Family} {p : Params} (h : S.Ready p)

def forward (S : Family) (p : Params) (b : Bool) (x : TwoTorus) := x - delta S.left b p x
def backward (S : Family) (p : Params) (b : Bool) (y : TwoTorus) := y + delta S.right b p y

def neighborhood (S : Family) (b : Bool) :=
  wind '' ball (if b then cpx S.a else 0) S.ε

theorem label {G : Charts} {side : Side}
    (hp : PairAt S.v side S.a S.ε G p) (b : Bool) (x : TwoTorus) :
    phaseExp (delta G b p x) ∈ neighborhood S b := by
  obtain ⟨x,rfl⟩ := surjective_tor x
  rw [delta_exp hp]
  refine ⟨_,?_,rfl⟩
  cases b
  · exact hp.near_lo _ (cpx_mem (by norm_num) x)
  exact hp.near_hi _ (cpx_mem (by norm_num) x)

include h

theorem equal_label {u : CPhase} {b c}
    (hb : u ∈ neighborhood S b) (hc : u ∈ neighborhood S c) : b = c := by
  have hn : Disjoint (neighborhood S false) (neighborhood S true) := by
    rw [disjoint_left]
    rintro _ ⟨v,hv,rfl⟩ ⟨w,hw,he⟩
    exact h.separate v hv w hw he.symm
  cases b <;> cases c
  · rfl
  · exact (disjoint_left.mp hn hb hc).elim
  · exact (disjoint_left.mp hn hc hb).elim
  rfl

theorem graph (x y : TwoTorus) :
    (Central.angular x,Central.angular y) ∈ locus (smooth S.v p) ↔
      ∃ b, forward S p b x = y := by
  rw [graph_criterion h.xz]
  exact exists_congr fun _ => by rw [forward,sub_eq_iff_eq_add,sub_eq_iff_eq_add,add_comm]

theorem match_sheets (b : Bool) (x y : TwoTorus) :
    forward S p b x = y ↔ backward S p b y = x := by
  have he (c) : x-y = delta S.left c p x ↔ forward S p c x = y := by
    rw [forward,sub_eq_iff_eq_add,sub_eq_iff_eq_add,add_comm]
  have hf (c) : x-y = delta S.right c p y ↔ backward S p c y = x := by
    rw [backward,sub_eq_iff_eq_add,add_comm,eq_comm]
  have hi : (∃ c, x-y = delta S.left c p x) ↔ ∃ c, x-y = delta S.right c p y :=
    (graph_criterion h.xz x y).symm.trans (graph_criterion h.yw x y)
  rw [← he,← hf]
  constructor
  · intro hb
    obtain ⟨c,hc⟩ := hi.mp ⟨b,hb⟩
    have : b = c := equal_label h (hb.symm ▸ label h.xz b x :
      phaseExp (x-y) ∈ neighborhood S b) (hc.symm ▸ label h.yw c y)
    rwa [this]
  · intro hb
    obtain ⟨c,hc⟩ := hi.mpr ⟨b,hb⟩
    have : b = c := equal_label h (hb.symm ▸ label h.yw b y :
      phaseExp (x-y) ∈ neighborhood S b) (hc.symm ▸ label h.xz c x)
    rwa [this]

theorem different (x : TwoTorus) : forward S p false x ≠ forward S p true x := by
  intro he
  have hu : delta S.left false p x = delta S.left true p x := sub_right_injective he
  have hf := label h.xz false x
  rw [hu] at hf
  exact Bool.false_ne_true (equal_label h hf (label h.xz true x))

def g (h : S.Ready p) (b : Bool) : TwoTorus ≃ₜ TwoTorus where
  toFun := forward S p b
  invFun := backward S p b
  left_inv _ := (match_sheets h b _ _).mp rfl
  right_inv _ := (match_sheets h b _ _).mpr rfl
  continuous_toFun := continuous_id.sub (delta_cont h.xz _)
  continuous_invFun := continuous_id.add (delta_cont h.yw _)

def f (h : S.Ready p) := (g h false).trans (g h true).symm

theorem step (x : TwoTorus) : g h true (f h x) = g h false x := (g h true).apply_symm_apply _

end K3HermanRings.Smoothing
end
