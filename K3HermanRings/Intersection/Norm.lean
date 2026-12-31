module

public import K3HermanRings.Intersection.Resultant
import Mathlib.Tactic

/-! # Resultants in both moving coordinates and all representative frames -/

@[expose] public noncomputable section

namespace K3HermanRings.Intersection

open Cover Projective Penteract Model Deck Filter
open scoped Topology

def arrange (i : Digit) (x z : Vec) : VPair := if i = 0 then ![x,z] else ![z,x]
def system (s : Param) (i : Digit) (Y : VPair) : System := fun x z => eqns s (arrange i x z) Y

variable {s : Param} {i : Digit} {Y : VPair} {p : Surface s} {x y u : Vec}

theorem system_proper (h : Good s) (hy : Valid Y) (i : Digit) : Proper (system s i Y) := by
  have hf := pencil_proper h hy
  fin_cases i
  · exact hf
  · exact ⟨⟨fun a b x u z => hf.right a b z x u,
      fun a b x z v => hf.left a b z v x⟩,hf.second,hf.first,
      fun t ht => by obtain ⟨x,z,hxz⟩ := hf.span t ht; exact ⟨z,x,hxz⟩⟩

theorem system_root (h : Good s) (hy : Valid Y) (hp : proj Y = p.val.2)
    (hx : x ≠ 0) (he : point x = p.val.1 i) : quad (system s i Y) x = 0 := by
  have hh : (p.val.1,proj Y) ∈ locus s := hp.symm ▸ p.property
  have hr : eqns s (rep p.val.1) Y = 0 := (projection_iff s hy).mp hh
  have hw : ∃ z, z ≠ 0 ∧ system s i Y (rep p.val.1 i) z = 0 := by
    fin_cases i
    · exact ⟨_,valid_rep p.val.1 1,hr⟩
    · exact ⟨_,valid_rep p.val.1 0,hr⟩
  obtain ⟨z,hz,hz'⟩ := hw
  obtain ⟨a,ha,he'⟩ := represents hx he
  change rep p.val.1 i = a • x at he'
  have hf := (system_proper h hy i).toBilinear
  rw [he',← one_smul ℂ z,hf.scale,mul_one,smul_eq_zero,or_iff_right ha] at hz'
  exact (hf.quad_kernel x).mpr ⟨z,hz,hz'⟩

theorem system_fiber (h : Good s) (hy : Valid Y) (hx : x ≠ 0)
    (he : quad (system s i Y) x = 0) :
    ∃ q : Surface s, q.val.2 = proj Y ∧ q.val.1 i = point x := by
  obtain ⟨z,hz,hc⟩ := ((system_proper h hy i).toBilinear.quad_kernel x).mp he
  have hv : Valid (arrange i x z) := by
    intro m
    fin_cases i <;> fin_cases m <;> first | exact hx | exact hz
  refine ⟨⟨_,(locus_iff s hv hy).mpr hc⟩,rfl,?_⟩
  fin_cases i <;> rfl

def Ratio (s : Param) (i : Digit) (Y : VPair) (x y : Vec) (c : ℂ) :=
  ∀ u, quad (system s i Y) u = c * factors x y u

structure Frames (h : Good s) (i : Digit) (p : Surface s) (x y : Vec) (Y : VPair) : Prop where
  nx : x ≠ 0
  ny : y ≠ 0
  valid : Valid Y
  first : point x = p.val.1 i
  second : point y = (A h p).val.1 i
  fixed : proj Y = p.val.2

variable {h : Good s}

theorem canonical_frames (h : Good s) (i : Digit) (p : Surface s) :
    Frames h i p (p.val.1 i).rep ((A h p).val.1 i).rep (rep p.val.2) :=
  ⟨(p.val.1 i).rep_ne_zero,((A h p).val.1 i).rep_ne_zero,valid_rep _,point_rep _,point_rep _,proj_rep _⟩

theorem Frames.exists_ratio (H : Frames h i p x y Y) :
    ∃ c, c ≠ 0 ∧ Ratio s i Y x y c := by
  have hf := system_proper h H.valid i
  have hz := system_root h H.valid H.fixed H.nx H.first
  have hp := system_root h H.valid (p := A h p) H.fixed H.ny H.second
  have hr (v : Vec) (hv : quad (system s i Y) v = 0) : factors x y v = 0 := by
    by_cases hn : v = 0
    · simp [hn,factors]
    obtain ⟨q,hq,he⟩ := system_fiber h H.valid hn hv
    have hq' : q ∈ ({p,A h p} : Set (Surface s)) := by rw [← A_fiber]; exact hq.trans H.fixed
    rw [factors,mul_eq_zero,← point_eq H.nx hn,← point_eq H.ny hn,H.first,H.second,← he]
    rcases hq' with rfl|e
    · exact Or.inl rfl
    · rw [Set.mem_singleton_iff] at e
      exact Or.inr (congrArg (fun a : Surface s => a.val.1 i) e.symm)
  obtain ⟨u,hu⟩ := hf.quad_nonzero
  obtain ⟨hn,hr'⟩ := factor_binary hf H.nx H.ny hz hp hr hu
  refine ⟨_,div_ne_zero hu hn,fun v => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff hn]
  exact hr' v

theorem Frames.unique (H : Frames h i p x y Y) {a b : ℂ} (ha : Ratio s i Y x y a)
    (hb : Ratio s i Y x y b) : a = b := by
  obtain ⟨u,hu⟩ := (system_proper h H.valid i).quad_nonzero
  rw [ha] at hu
  exact mul_right_cancel₀ (right_ne_zero_of_mul hu) ((ha u).symm.trans (hb u))

theorem system_scale (s : Param) (i : Digit) (Y : VPair) (b : Vec) (u : Vec) :
    quad (system s i (fun j => b j • Y j)) u = (b 0 * b 1)^2 * quad (system s i Y) u := by
  have he (z) : system s i (fun j => b j • Y j) u z = (b 0*b 1) • system s i Y u z := by
    simpa [system] using eqns_scale s (arrange i u z) Y 1 b
  rw [quad,he,he,det_smul_left,det_smul_right,quad,sq,← mul_assoc]

theorem Ratio.scale {c : ℂ} (hc : Ratio s i Y x y c) {a d : ℂ} (ha : a ≠ 0) (hd : d ≠ 0)
    (b : Vec) : Ratio s i (fun j => b j • Y j) (a • x) (d • y)
      ((b 0 * b 1)^2 * c / (a*d)) := by
  intro v
  rw [system_scale,hc,factors,factors,det_smul_left,det_smul_left]
  field_simp

end K3HermanRings.Intersection
end
