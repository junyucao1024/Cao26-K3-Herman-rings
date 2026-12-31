module

public import K3HermanRings.Numerals
public import K3HermanRings.Cover.Projection
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# The determinantal model of a fiber

The contraction is a matrix with two columns. Its kernel recovers the
forgotten factor. The determinant is a binary quadratic on the first
moving factor, and the rank conditions rule out the zero quadratic.
-/

@[expose] public noncomputable section

open scoped K3HermanRings.Numerals

namespace K3HermanRings.Cover

open Model Projective

def quad (F : System) (x : Vec) := det (F x (basis 0)) (F x (basis 1))

def polar (F : System) (x u : Vec) :=
  det (F x (basis 0)) (F u (basis 1)) + det (F u (basis 0)) (F x (basis 1))

variable {F : System}

theorem expand_basis (x : Vec) : x = x 0 • basis 0 + x 1 • basis 1 := by
  funext i
  fin_cases i <;> simp

theorem Bilinear.columns (h : Bilinear F) (x z : Vec) :
    F x z = z 0 • F x (basis 0) + z 1 • F x (basis 1) := by
  exact (congrArg (F x) (expand_basis z)).trans (h.right _ _ _ _ _)

theorem Bilinear.minor (h : Bilinear F) (x z v : Vec) :
    det (F x z) (F x v) = det z v * quad F x := by
  rw [h.columns x z,h.columns x v]
  simp only [quad,det_add_left,det_add_right,det_smul_right,det_smul_left,det_self,
    det_swap (F x (basis 1)) (F x (basis 0))]
  unfold det
  ring

theorem Bilinear.quad_kernel (h : Bilinear F) (x : Vec) :
    quad F x = 0 ↔ ∃ z, z ≠ 0 ∧ F x z = 0 := by
  constructor
  · intro he
    by_cases hz : F x (basis 0) = 0
    · exact ⟨_,basis_ne _,hz⟩
    have he' : det (F x (basis 1)) (F x (basis 0)) = 0 := by rw [det_swap,← quad,he,neg_zero]
    obtain ⟨c,hc⟩ := (det_span hz).mp he'
    refine ⟨![-c,1],rep_ne (i := 1) one_ne_zero,?_⟩
    rw [h.columns,← hc]
    simp
  · rintro ⟨z,hz,he⟩
    obtain ⟨w,hw⟩ := exists_other hz
    have hh := h.minor x z w
    rw [he,det_zero_left,eq_comm,mul_eq_zero,or_iff_right hw] at hh
    exact hh

theorem Bilinear.quad_expand (h : Bilinear F) (x u : Vec) (a b : ℂ) :
    quad F (a • x + b • u) =
      a^2 * quad F x + a*b * polar F x u + b^2 * quad F u := by
  simp only [quad,polar,h.left,det_add_left,det_add_right,det_smul_left,det_smul_right]
  ring

theorem Bilinear.affine (h : Bilinear F) (x u : Vec) (b : ℂ) :
    quad F (x + b • u) = quad F u * (b*b) + polar F x u * b + quad F x := by
  have he := h.quad_expand x u 1 b
  rw [one_smul] at he
  rw [he]
  ring

theorem quadratic_root {a : ℂ} (ha : a ≠ 0) (b c : ℂ) : ∃ t, a * (t*t) + b*t + c = 0 := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (discrim a b c) (by decide : 0 < 2)
  rw [sq] at hs
  exact ⟨_,(quadratic_eq_zero_iff ha hs.symm _).mpr (Or.inl rfl)⟩

theorem Bilinear.quad_has_root (h : Bilinear F) : ∃ x, x ≠ 0 ∧ quad F x = 0 := by
  by_cases hn : quad F (basis 1) = 0
  · exact ⟨_,basis_ne _,hn⟩
  obtain ⟨t,ht⟩ := quadratic_root hn (polar F (basis 0) (basis 1)) (quad F (basis 0))
  refine ⟨basis 0 + t • basis 1,rep_ne (i := 0) (by simp),?_⟩
  rw [h.affine,ht]

theorem Bilinear.has_point (h : Bilinear F) : ∃ w, Valid w ∧ Cut F w := by
  obtain ⟨x,hx,hq⟩ := h.quad_has_root
  obtain ⟨z,hz,he⟩ := (h.quad_kernel _).mp hq
  exact ⟨![x,z],Fin.forall_fin_two.mpr ⟨hx,hz⟩,he⟩

theorem Proper.quad_nonzero (h : Proper F) : ∃ u, quad F u ≠ 0 := by
  by_contra! hz
  obtain ⟨w,hw,he⟩ := h.toBilinear.has_point
  obtain ⟨m,hm⟩ := transversal hw
  have hd (x : Vec) : det (F x (w 1)) (F x (m 1)) = 0 := by
    rw [h.toBilinear.minor,hz,mul_zero]
  have ha := h.first_nonzero (hw 1) he (hm 0)
  have hc := hd (m 0)
  apply h.spanning he (hm 0) (hm 1) _ ha (det_self _) _ hc
  have hh := hd ((1:ℂ) • w 0 + (1:ℂ) • m 0)
  rw [h.left,h.left,show F _ _ = 0 from he] at hh
  simpa [det_add_right,hc] using hh

theorem Proper.quad_away {u : Vec} (_h : Proper F) (hu : quad F u ≠ 0) : u ≠ 0 := by
  intro he
  have hl := _h.left 0 0 u u (basis 0)
  have hz : F 0 (basis 0) = 0 := by simpa using hl
  exact hu (by rw [he,quad,hz,det_zero_left])

theorem projection_surjective (s : Param) :
    Function.Surjective (fun p : Surface s => p.val.2) := by
  intro y
  obtain ⟨w,hw,he⟩ := (pencil_bilinear s (rep y)).has_point
  refine ⟨⟨(proj w,y),?_⟩,rfl⟩
  exact ((pencil_bilinear s (rep y)).fiber_iff hw).mpr he

end K3HermanRings.Cover
end
