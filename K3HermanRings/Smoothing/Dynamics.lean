module

public import K3HermanRings.Smoothing.Diffeomorphisms
public import K3HermanRings.Cover.Deck
import Mathlib.Tactic

/-! # The two real graphs and the central return map -/

@[expose] public noncomputable section

namespace K3HermanRings.Smoothing

open Projective Model Penteract Graph Deck Set Filter Metric
open scoped Topology Real



variable {S : Family} {p : Params} (h : S.Ready p)

def onGraph (h : S.Ready p) (b : Bool) (x : TwoTorus) : Surface (smooth S.v p) :=
  ⟨(Central.angular x,Central.angular (g h b x)),(graph h _ _).mpr ⟨b,rfl⟩⟩

theorem on_real (b : Bool) (x : TwoTorus) :
    onGraph h b x ∈ realLocus (smooth S.v p) := ⟨Central.angular_real _,Central.angular_real _⟩

theorem both :
    realLocus (smooth S.v p) = range (onGraph h false) ∪ range (onGraph h true) := by
  ext q
  constructor
  · intro hq
    obtain ⟨x,hx⟩ := Central.angular_onto hq.1
    obtain ⟨y,hy⟩ := Central.angular_onto hq.2
    obtain ⟨b,hb⟩ := (graph h x y).mp (by rw [hx,hy]; exact q.property)
    have he : onGraph h b x = q := Subtype.ext
      (Prod.ext hx ((congrArg Central.angular hb).trans hy))
    cases b
    · exact Or.inl ⟨x,he⟩
    exact Or.inr ⟨x,he⟩
  rintro (⟨x,rfl⟩|⟨x,rfl⟩) <;> exact on_real h _ _

theorem disjoint : Disjoint (range (onGraph h false)) (range (onGraph h true)) := by
  rw [disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,he⟩
  have hxy : y = x := Central.angular_inj (congrArg (fun p => p.val.1) he)
  subst y
  exact different h x (Central.angular_inj (congrArg (fun p => p.val.2) he.symm))

theorem deck_return (hs : Good (smooth S.v p)) (x : TwoTorus) :
    T hs (onGraph h false x) = onGraph h false (f h x) := by
  have h₁ : A hs (onGraph h false x) = onGraph h true (f h x) :=
    A_flips hs (congrArg Central.angular (step h x).symm)
      (by
        intro e
        exact Set.disjoint_left.mp (disjoint h) (mem_range_self x) ⟨f h x,e.symm⟩)
  change B hs (A hs _) = _
  rw [h₁]
  refine B_flips hs rfl ?_
  intro he
  apply different h (f h x)
  exact Central.angular_inj (congrArg (fun p => p.val.2) he.symm)

theorem zero_graph {a : Phase} (h₀ : S.Ready (0,a)) (hl : AtCenter S.left a)
    (b : Bool) (x : TwoTorus) :
    g h₀ b x = x - (if b then tor a else 0) := by
  change forward S _ _ _ = _
  rw [forward,centered _ hl]

theorem rotation {a : Phase} (h₀ : S.Ready (0,a)) (hl : AtCenter S.left a)
    (x : TwoTorus) : f h₀ x = x + tor a := by
  apply (g h₀ true).injective
  rw [step,zero_graph h₀ hl,zero_graph h₀ hl]
  simp

end K3HermanRings.Smoothing
end
