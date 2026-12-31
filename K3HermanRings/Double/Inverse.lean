module

public import K3HermanRings.Double.Polar
import Mathlib.Tactic

/-! # Polynomial inverse in the moving factors -/

@[expose] public noncomputable section

namespace K3HermanRings.Double

open Projective Geometry Cover Model Penteract Deck Intersection Set Filter Cech MvPolynomial
open scoped Topology

variable {s : Param} {p : Surface s} {e b : Indices}

variable {F : System} {x u w : Vec} {D : ℂ}

theorem polar_expand (hf : Bilinear F) (x u : Vec) (a b : ℂ) :
    polar F (a • x + b • u) u = a * polar F x u + b * (2 * quad F u) := by
  rw [polar,hf.left,hf.left]
  simp only [det_add_left,det_add_right,det_smul_left,det_smul_right,polar,quad]
  ring

def recover (F : System) (x u : Vec) (D : ℂ) : Vec :=
  (2 * quad F u) • x + (D * det x u - polar F x u) • u

theorem recovered (hf : Bilinear F) (hx : det x u ≠ 0) (hq : quad F u ≠ 0)
    (hw : w ≠ 0) (he : quad F w = 0) (hd : det w u ≠ 0 → polar F w u = D * det w u) :
    recover F x u D ≠ 0 ∧ point (recover F x u D) = point w := by
  obtain ⟨a,b,hw'⟩ := decompose hx w
  have ha : a ≠ 0 := by
    intro ha
    rw [hw',hf.quad_expand,ha] at he
    have hb : b = 0 := by simpa [hq] using he
    exact hw (by simp [hw',ha,hb])
  have hd' := hd (by rw [hw',det_add_left,det_smul_left,det_smul_left,det_self,mul_zero,add_zero]; exact mul_ne_zero ha hx)
  rw [hw',polar_expand hf,det_add_left,det_smul_left,det_smul_left,
    det_self,mul_zero,add_zero] at hd'
  have hc : a • recover F x u D = (2 * quad F u) • w := by
    rw [hw',recover,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
      mul_comm a (2 * _),show a * (D * det x u - polar F x u) = 2 * quad F u * b by
        linear_combination -hd']
  have hn : 2 * quad F u ≠ 0 := mul_ne_zero two_ne_zero hq
  have hm : recover F x u D ≠ 0 := fun hz =>
    smul_ne_zero hn hw (by rw [← hc,hz,smul_zero])
  exact ⟨hm,by rw [← point_smul ha hm,hc,point_smul hn hw]⟩

def move (e : Indices) (i : Digit) (j : Fin 3) (p : Surface s) :=
  recover (binary e p i) (originPt j) (infinityPt j) (orientation i * W e p)

theorem move_eq (h : Good s) (hp : p ∈ U s e) {i : Digit} {j : Fin 3}
    (hq : quad (binary e p i) (infinityPt j) ≠ 0) :
    move e i j p ≠ 0 ∧ point (move e i j p) = p.val.1 i := by
  have ht := recovered (proper_binary h e p i).toBilinear (frame_independent j) hq
    (p.val.1 i).rep_ne_zero (root_of h hp i) (fun hu => derivative h hp i hu)
  exact ⟨ht.1,ht.2.trans (point_rep _)⟩

theorem basis_pair (d : Digit) : det (basis d) (basis (d+1)) ≠ 0 := by
  fin_cases d <;> simp [det]

theorem formula (h : Good s) (hp : p ∈ U s e) {d : Digit}
    (hx : (p.val.1 0).rep d ≠ 0) :
    W e p = (polar (binary e p 0) (basis d) (basis (d+1)) +
      affine d (p.val.1 0) * (2 * quad (binary e p 0) (basis (d+1)))) /
        det (basis d) (basis (d+1)) := by
  let w := (p.val.1 0).rep
  have he : w = w d • basis d + w (d+1) • basis (d+1) := by
    fin_cases d
    · exact expand_basis _
    · rw [add_comm]; exact expand_basis _
  have hd : det w (basis (d+1)) = w d * det (basis d) (basis (d+1)) := by
    conv => lhs; rw [he,det_add_left,det_smul_left,det_smul_left,det_self,mul_zero,add_zero]
  have ht := derivative h hp 0 (u := basis (d+1)) (hd ▸ mul_ne_zero hx (basis_pair d))
  change polar (binary e p 0) w _ = 1 * W e p * det w _ at ht
  rw [hd,one_mul] at ht
  conv at ht => lhs; rw [he,polar_expand (proper_binary h _ _ _).toBilinear]
  rw [eq_div_iff (basis_pair d),affine]
  apply mul_left_cancel₀ (show w d ≠ 0 from hx)
  change _ = w d * (_ + w (d+1) / w d * _)
  rw [mul_add,← mul_assoc (w d) (_ / _),mul_div_cancel₀ _ hx]
  linear_combination -ht

end K3HermanRings.Double
end
