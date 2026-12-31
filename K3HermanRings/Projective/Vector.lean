module

public import K3HermanRings.Numerals
public import K3HermanRings.Model.Binary
public import Mathlib.Topology.Algebra.Projectivization
import Mathlib.Tactic

/-! # Binary homogeneous vectors and determinants -/

@[expose] public noncomputable section

open scoped K3HermanRings.Numerals

namespace K3HermanRings

abbrev Vec := PairVec ℂ
abbrev PLine := Projectivization ℂ Vec
abbrev VPair := Digit → Vec
abbrev PPair := Digit → PLine
abbrev Ambient := PPair × PPair

namespace Projective

def det (v w : Vec) := v 0 * w 1 - v 1 * w 0

variable (v w u : Vec) (a : ℂ)

@[simp] theorem det_self : det v v = 0 := by unfold det; ring
@[simp] theorem det_zero_left : det 0 v = 0 := by simp [det]
@[simp] theorem det_zero_right : det v 0 = 0 := by simp [det]
theorem det_swap : det v w = -det w v := by unfold det; ring

theorem det_smul_left : det (a • v) w = a * det v w := by
  simp only [det,Pi.smul_apply,smul_eq_mul]; ring
theorem det_smul_right : det v (a • w) = a * det v w := by
  simp only [det,Pi.smul_apply,smul_eq_mul]; ring
theorem det_add_left : det (v+w) u = det v u + det w u := by
  simp only [det,Pi.add_apply]; ring
theorem det_add_right : det u (v+w) = det u v + det u w := by
  simp only [det,Pi.add_apply]; ring

theorem det_relation :
    det w u • v + det u v • w + det v w • u = 0 := by
  funext i
  fin_cases i <;> simp [det] <;> ring

theorem det_formula : det v w • u = det u w • v + det v u • w := by
  funext i
  fin_cases i <;> simp [det] <;> ring

theorem det_independent {v w : Vec} (h : det v w ≠ 0) {a b : ℂ}
    (he : a • v + b • w = 0) : a = 0 ∧ b = 0 := by
  have h₁ := congrArg (fun y => det y w) he
  have h₂ := congrArg (fun y => det v y) he
  simp [det_add_left,det_add_right,det_smul_left,det_smul_right,h] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem binary_ne {v : Vec} (h : v ≠ 0) : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
  simp only [Ne,funext_iff,Fin.forall_fin_two,Pi.zero_apply,not_and_or] at h
  exact h

theorem exists_other {v : Vec} (h : v ≠ 0) : ∃ w, det v w ≠ 0 := by
  rcases binary_ne h with h|h
  · exact ⟨![0,1],by simp [det,h]⟩
  · exact ⟨![1,0],by simp [det,h]⟩

theorem det_span {v w : Vec} (hw : w ≠ 0) :
    det v w = 0 ↔ ∃ a : ℂ, a • w = v := by
  constructor
  · intro he
    obtain ⟨u,hu⟩ := exists_other hw
    have hh := det_formula w u v
    rw [det_swap w v,he,neg_zero,zero_smul,add_zero] at hh
    exact ⟨(det w u)⁻¹ * det v u, by rw [mul_smul,← hh,inv_smul_smul₀ hu]⟩
  · rintro ⟨k,rfl⟩
    rw [det_smul_left,det_self,mul_zero]

theorem decompose {v w : Vec} (h : det v w ≠ 0) (u : Vec) :
    ∃ a b : ℂ, u = a • v + b • w := by
  refine ⟨(det v w)⁻¹ * det u w,(det v w)⁻¹ * det v u,?_⟩
  rw [mul_smul,mul_smul,← smul_add,← det_formula,inv_smul_smul₀ h]

@[fun_prop] theorem continuous_det {X : Type*} [TopologicalSpace X] {f g : X → Vec}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => det (f x) (g x)) := by
  unfold det; fun_prop

theorem det_star : det (star v) (star w) = star (det v w) := by
  simp [det,mul_comm]

def point (v : Vec) : PLine :=
  if h : v ≠ 0 then Projectivization.mk ℂ v h else Classical.ofNonempty

theorem point_of_ne {v : Vec} (h : v ≠ 0) : point v = Projectivization.mk ℂ v h := dite_eq_left h

@[simp] theorem point_rep (x : PLine) : point x.rep = x := by
  rw [point_of_ne x.rep_ne_zero, Projectivization.mk_rep]

theorem point_eq {v w : Vec} (hv : v ≠ 0) (hw : w ≠ 0) :
    point v = point w ↔ det v w = 0 := by
  rw [point_of_ne hv,point_of_ne hw,Projectivization.mk_eq_mk_iff',det_span hw]

theorem point_smul {v : Vec} {a : ℂ} (ha : a ≠ 0) (hv : v ≠ 0) :
    point (a • v) = point v := by
  rw [point_eq (smul_ne_zero ha hv) hv, det_smul_left,det_self,mul_zero]

theorem represents {v : Vec} {p : PLine} (hv : v ≠ 0) (h : point v = p) :
    ∃ a : ℂ, a ≠ 0 ∧ p.rep = a • v := by
  have hh : point p.rep = point v := (point_rep _).trans h.symm
  obtain ⟨a,ha⟩ := (det_span hv).mp ((point_eq p.rep_ne_zero hv).mp hh)
  refine ⟨a,?_,ha.symm⟩
  rintro rfl
  exact p.rep_ne_zero (ha.symm.trans (zero_smul _ _))

end Projective
end K3HermanRings
end
