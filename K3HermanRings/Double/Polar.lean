module

public import K3HermanRings.Double.Regular
import Mathlib.Tactic

/-! # A signed derivative of each of the two binary resultants -/

@[expose] public noncomputable section

namespace K3HermanRings.Double

open Projective Geometry Cover Model Penteract Deck Intersection Set Filter Cech MvPolynomial
open scoped Topology

variable {s : Param} {p : Surface s} {e b : Indices}

def oriented (i : Digit) (F : System) : System := if i = 0 then F else fun x z => F z x

def orientation (i : Digit) : ℂ := if i = 0 then 1 else -1

theorem proper_oriented {F : System} (h : Proper F) (i : Digit) : Proper (oriented i F) := by
  unfold oriented
  split
  · exact h
  · exact h.transpose

theorem polarized {F : System} (hf : Proper F) {w m : VPair} (hw : Cut F w) (i : Digit) :
    det (w (i+1)) (m (i+1)) * polar (oriented i F) (w i) (m i) =
      orientation i * jac F w m := by
  fin_cases i
  · have he := hf.toBilinear.polar (w 0) (m 0) (w 1) (m 1)
    rw [show F (w 0) (w 1) = 0 from hw,det_zero_left,zero_add] at he
    simpa [orientation,oriented,jac,dx,dz] using he
  · have he := hf.transpose.toBilinear.polar (w 1) (m 1) (w 0) (m 0)
    rw [show F (w 0) (w 1) = 0 from hw,det_zero_left,zero_add,det_swap (F (w 0) (m 1))] at he
    simpa [orientation,oriented,jac,dx,dz] using he

def binary (e : Indices) (p : Surface s) (i : Digit) :=
  oriented i (Cover.pencil s (fixed e (Y e p)))

theorem proper_binary (h : Good s) (e : Indices) (p : Surface s) (i : Digit) :
    Proper (binary e p i) := proper_oriented (pencil_proper h (fixed_valid _ _)) _

theorem fiber_eq (hp : p ∈ U s e) :
    Cut (Cover.pencil s (fixed e (Y e p))) (rep p.val.1) :=
  (projection_iff _ (fixed_valid _ _)).mp (by rw [← read_base hp]; exact p.property)

theorem root_of (h : Good s) (hp : p ∈ U s e) (i : Digit) :
    quad (binary e p i) (p.val.1 i).rep = 0 := by
  rw [(proper_binary h e p i).toBilinear.quad_kernel]
  refine ⟨_,(p.val.1 (i+1)).rep_ne_zero,?_⟩
  fin_cases i <;> exact fiber_eq hp

theorem derivative (h : Good s) (hp : p ∈ U s e) (i : Digit) {u : Vec}
    (hu : det (p.val.1 i).rep u ≠ 0) :
    polar (binary e p i) (p.val.1 i).rep u =
      (orientation i * W e p) * det (p.val.1 i).rep u := by
  let w := rep p.val.1
  obtain ⟨v,hv⟩ := transversal (valid_rep p.val.1)
  let m := Function.update v i u
  have ht : Transverse w m := by
    intro j
    by_cases he : j = i
    · subst j; simpa [m,w,rep] using hu
    simpa [m,he] using hv j
  let F : PairFrame := ⟨w,m,ht⟩
  have he := polarized (m := m) (pencil_proper h (fixed_valid _ _)) (fiber_eq hp) i
  have hwt : F.wt = det (w (i+1)) (m (i+1)) * det (w i) u := by
    have hv' : F.wt = det (w (i+1)) (m (i+1)) * det (w i) (m i) := by
      fin_cases i
      · exact mul_comm _ _
      · rfl
    simpa [m] using hv'
  have hv' := value h (fixed_valid _ _) (read_base hp) (X := F) (proj_rep _)
  rw [rootWith,eq_div_iff F.wt_ne,hwt] at hv'
  change W e p * _ = jac _ w m at hv'
  rw [show m i = u from Function.update_self ..,← hv'] at he
  apply mul_left_cancel₀ (ht (i+1))
  exact he.trans (by change _ = _ * (_ * det (w i) u); ring)

end K3HermanRings.Double
end
