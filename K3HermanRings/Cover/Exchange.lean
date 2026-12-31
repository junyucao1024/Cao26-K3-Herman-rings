module

public import K3HermanRings.Cover.Residual
import Mathlib.Tactic

/-! # The exchange is intrinsic on the fiber -/

@[expose] public noncomputable section

namespace K3HermanRings.Cover

open Projective Set

variable {X : Type*} {U : Set X} {x y : X}

def Exchanges (U : Set X) (x y : X) := y ∈ U ∧ ∀ z ∈ U, x ≠ z → z = y

def exchange (U : Set X) (x : X) :=
  open Classical in
  if h : ∃ y, Exchanges U x y then h.choose else x

theorem Exchanges.unique {z : X} (h : Exchanges U x y) (k : Exchanges U x z) : y = z := by
  by_cases he : x = y
  · by_cases he' : x = z
    · exact he.symm.trans he'
    · exact (h.2 z k.1 he').symm
  · exact k.2 y h.1 he

theorem Exchanges.value (h : Exchanges U x y) : exchange U x = y := by
  have he : ∃ y, Exchanges U x y := ⟨y,h⟩
  rw [exchange,dite_eq_left he]
  exact he.choose_spec.unique h

theorem Exchanges.symm (h : Exchanges U x y) (hx : x ∈ U) : Exchanges U y x := by
  refine ⟨hx,fun z hz hn => ?_⟩
  by_contra he
  exact hn (h.2 z hz (Ne.symm he)).symm

theorem Exchanges.transport {V : Set X} (h : Exchanges U x y) {f : X → X}
    (hf : Function.Involutive f) (hU : ∀ u ∈ U, f u ∈ V)
    (hV : ∀ v ∈ V, f v ∈ U) : Exchanges V (f x) (f y) := by
  refine ⟨hU _ h.1,fun z hz hn => ?_⟩
  have he : x ≠ f z := fun he => hn ((congrArg f he).trans (hf _))
  exact (hf _).symm.trans (congrArg f (h.2 _ (hV _ hz) he))

variable {F : System} {w m : VPair} {p q : PPair}

theorem Proper.residual_exchanges (h : Proper F) (hw : Valid w) (he : Cut F w)
    (hm : Transverse w m) :
    Exchanges (Fiber F) (proj w) (proj (residual F w m)) := by
  refine ⟨(h.toBilinear.fiber_iff (h.residual_valid hw he hm)).mpr
    (h.toBilinear.residual_cut he m),?_⟩
  intro q hq hn
  have he' : proj w ≠ proj (rep q) := by rwa [proj_rep]
  simpa only [proj_rep] using residual_unique h hw he hm (valid_rep q) hq he'

theorem Proper.exchanges (h : Proper F) (hp : p ∈ Fiber F) :
    Exchanges (Fiber F) p (exchange (Fiber F) p) := by
  obtain ⟨m,hm⟩ := transversal (valid_rep p)
  have he := h.residual_exchanges (valid_rep p) hp hm
  rw [proj_rep] at he
  rwa [he.value]

theorem Proper.involutive (h : Proper F) (hp : p ∈ Fiber F) :
    exchange (Fiber F) (exchange (Fiber F) p) = p := ((h.exchanges hp).symm hp).value

theorem Proper.flip (h : Proper F) (hp : p ∈ Fiber F) (hq : q ∈ Fiber F) (hne : p ≠ q) :
    exchange (Fiber F) p = q := ((h.exchanges hp).2 _ hq hne).symm

theorem Proper.pair (h : Proper F) (hp : p ∈ Fiber F) :
    Fiber F = {p,exchange (Fiber F) p} := by
  ext q
  obtain ⟨h₁,h₂⟩ := h.exchanges hp
  simp only [Set.mem_insert_iff,mem_singleton_iff]
  exact ⟨fun hq => or_iff_not_imp_left.mpr (fun hn => h₂ q hq (Ne.symm hn)),
    fun he => he.elim (fun e => e.symm ▸ hp) (fun e => e.symm ▸ h₁)⟩

theorem Proper.fixed_iff (h : Proper F) (hw : Valid w) (he : Cut F w)
    (hm : Transverse w m) :
    exchange (Fiber F) (proj w) = proj w ↔ jac F w m = 0 := by
  rw [(h.residual_exchanges hw he hm).value,eq_comm,residual_eq_self h hw he hm]

end K3HermanRings.Cover
end
