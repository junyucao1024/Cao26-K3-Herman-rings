module

public import K3HermanRings.Projective.Pair
import Mathlib.Tactic

/-! # Two bilinear equations in two binary variables -/

@[expose] public noncomputable section

namespace K3HermanRings.Cover

open Projective

abbrev System := Vec → Vec → Vec

structure Bilinear (F : System) : Prop where
  left : ∀ (a b : ℂ) (x u z : Vec), F (a • x + b • u) z = a • F x z + b • F u z
  right : ∀ (a b : ℂ) (x z v : Vec), F x (a • z + b • v) = a • F x z + b • F x v

/-- No vertical line, no horizontal line, and independent equations. -/
structure Proper (F : System) : Prop extends Bilinear F where
  first : ∀ x, x ≠ 0 → ∃ z, F x z ≠ 0
  second : ∀ z, z ≠ 0 → ∃ x, F x z ≠ 0
  span : ∀ t, t ≠ 0 → ∃ x z, det t (F x z) ≠ 0

def Cut (F : System) (w : VPair) := F (w 0) (w 1) = 0
def Fiber (F : System) := {p : PPair | Cut F (rep p)}
def Transverse (w m : VPair) := ∀ i, det (w i) (m i) ≠ 0

theorem transversal {w : VPair} (hw : Valid w) : ∃ m, Transverse w m := by
  choose m hm using fun i => exists_other (hw i)
  exact ⟨m,hm⟩

variable {F : System} {w m : VPair} {x z u v : Vec}

theorem Bilinear.scale (h : Bilinear F) (a b : ℂ) (x z : Vec) :
    F (a • x) (b • z) = (a*b) • F x z := by
  have hl := h.left a 0 x x (b • z)
  have hr := h.right b 0 x z z
  simp only [zero_smul,add_zero] at hl hr
  rw [hl,hr,smul_smul]

theorem Bilinear.fiber_iff (h : Bilinear F) (hw : Valid w) :
    proj w ∈ Fiber F ↔ Cut F w := by
  obtain ⟨a,ha,he⟩ := scale_rep hw rfl
  change Cut F (rep (proj w)) ↔ Cut F w
  rw [he,Cut,Cut,h.scale,smul_eq_zero]
  simp [ha]

theorem Proper.first_nonzero (h : Proper F) (hz : z ≠ 0)
    (hx : F x z = 0) (hu : det x u ≠ 0) : F u z ≠ 0 := by
  intro h'
  obtain ⟨y,hy⟩ := h.second _ hz
  obtain ⟨a,b,rfl⟩ := decompose hu y
  rw [h.left,hx,h',smul_zero,smul_zero,add_zero] at hy
  exact hy rfl

theorem Proper.second_nonzero (h : Proper F) (hx : x ≠ 0)
    (hz : F x z = 0) (hv : det z v ≠ 0) : F x v ≠ 0 := by
  intro h'
  obtain ⟨y,hy⟩ := h.first _ hx
  obtain ⟨a,b,rfl⟩ := decompose hv y
  rw [h.right,hz,h',smul_zero,smul_zero,add_zero] at hy
  exact hy rfl

theorem Proper.unique_right (h : Proper F) (hx : x ≠ 0)
    (he : F x z = 0) (he' : F x v = 0) : det z v = 0 := by
  by_contra hn
  exact h.second_nonzero hx he hn he'

theorem Proper.unique_left (h : Proper F) (hz : z ≠ 0)
    (he : F x z = 0) (he' : F u z = 0) : det x u = 0 := by
  by_contra hn
  exact h.first_nonzero hz he hn he'

theorem Bilinear.expand (h : Bilinear F) (he : F x z = 0)
    (u v : Vec) (a b c d : ℂ) :
    F (a • x + b • u) (c • z + d • v) =
      (b*c) • F u z + (a*d) • F x v + (b*d) • F u v := by
  rw [h.left,h.right,h.right,he,smul_zero,zero_add,smul_add,smul_smul,smul_smul,smul_smul]
  abel

theorem Proper.spanning (h : Proper F) (he : F x z = 0)
    (hu : det x u ≠ 0) (hv : det z v ≠ 0) (t : Vec) (ht : t ≠ 0)
    (h₁ : det t (F u z) = 0) (h₂ : det t (F x v) = 0) :
    det t (F u v) ≠ 0 := by
  intro h₃
  obtain ⟨r,s,hrs⟩ := h.span t ht
  obtain ⟨a,b,rfl⟩ := decompose hu r
  obtain ⟨c,d,rfl⟩ := decompose hv s
  rw [h.toBilinear.expand he] at hrs
  simp [det_add_right,det_smul_right,h₁,h₂,h₃] at hrs

theorem Proper.same_or_ne {n : VPair} (h : Proper F) (hw : Valid w) (hn : Valid n)
    (h₁ : Cut F w) (h₂ : Cut F n) (he : proj w ≠ proj n) : Transverse w n := by
  intro i hi
  apply he
  rw [proj_eq hw hn,Fin.forall_fin_two]
  fin_cases i
  · change det (w 0) (n 0) = 0 at hi
    refine ⟨hi,?_⟩
    obtain ⟨a,ha⟩ := (det_span (hn 0)).mp hi
    have he' : F (w 0) (n 1) = 0 := by
      rw [← ha, ← one_smul ℂ (n 1), h.toBilinear.scale, show F _ _ = 0 from h₂,smul_zero]
    exact h.unique_right (hw 0) h₁ he'
  · change det (w 1) (n 1) = 0 at hi
    refine ⟨?_,hi⟩
    obtain ⟨a,ha⟩ := (det_span (hn 1)).mp hi
    have he' : F (n 0) (w 1) = 0 := by
      rw [← ha,← one_smul ℂ (n 0), h.toBilinear.scale, show F _ _ = 0 from h₂,smul_zero]
    exact h.unique_left (hw 1) h₁ he'

end K3HermanRings.Cover
end
