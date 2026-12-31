module

public import K3HermanRings.Central.Rotation
import Mathlib.Tactic

/-! # Two algebraic graphs and the remaining components at the complex poles -/

@[expose] public noncomputable section

namespace K3HermanRings.Central

open Projective Model Penteract Graph Set Filter Metric
open scoped Topology Real



theorem factor (t : Phase) (x y : PPair) (i) :
    bilinear (t i : ℂ) (rep x i) (rep y i) = 0 ↔ x i = rotate t y i := by
  have he := point_eq (valid_rep x i) (lift_valid t (valid_rep y) i)
  rw [lift,relation,neg_eq_zero,rep,point_rep] at he
  exact he.symm

theorem factor_zero (x y : PPair) (i) :
    bilinear 0 (rep x i) (rep y i) = 0 ↔ x i = y i := by
  simpa only [Pi.zero_apply,Complex.ofReal_zero,rotate_zero] using factor 0 x y i

theorem components (t : Phase) (x y : PPair) :
    (x,y) ∈ locus (central t) ↔ x = y ∨ x = rotate t y ∨
      ∃ i, x i = y i ∧ x i = rotate t y i := by
  refine (Model.decomposition t (rep x 0) (rep y 0) (rep x 1) (rep y 1)).trans ?_
  simp only [factor_zero,factor,funext_iff,Fin.forall_fin_two,Fin.exists_fin_two]

def Free (t : Phase) (y : PPair) := ∀ i, y i ≠ rotate t y i

theorem free_open (t : Phase) : IsOpen {y | Free t y} := by
  simp only [Free,ofPred_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_apply i) ?_
  exact (continuous_apply i).comp (rotate_cont.comp (continuous_const.prodMk continuous_id))

theorem free_dirs {t : Phase} (ht : ∀ i, t i ≠ 0) (z : CPhase) : Free t (dirs z) := by
  intro i he
  change point (lines z i) = point (lift t (rep (proj (lines z))) i) at he
  have he' := congrFun (rotate_proj t (lines_valid z)) i
  have eq : point (lines z i) = point (move (t i) (lines z i)) := he.trans he'
  rw [point_eq (lines_valid z i) (move_ne _ (lines_valid z i)),relation,neg_eq_zero,
    lines,cayley_bilinear,sub_self,sn_zero,cs_zero,mul_one,zero_sub,neg_eq_zero] at eq
  exact ht i (Complex.ofReal_eq_zero.mp eq)

theorem free_real {t : Phase} (ht : ∀ i, t i ≠ 0) {y : PPair} (hy : conjPair y = y) :
    Free t y := by
  obtain ⟨z,rfl⟩ := (dirs_real _).mp hy
  exact free_dirs ht _

def offset (t : Phase) (b : Bool) : Phase := if b then t else 0

def sectionY (t : Phase) (b : Bool) (y : PPair) : Surface (central t) :=
  ⟨(rotate (offset t b) y,y), (components t _ _).2 (by cases b <;> simp [offset])⟩

def sectionX (t : Phase) (b : Bool) (x : PPair) :=
  sectionY t b (rotate (-offset t b) x)

@[simp] theorem x_coord (t : Phase) (b : Bool) (x : PPair) :
    (sectionX t b x).val.1 = x := by
  change rotate (offset t b) (rotate (-offset t b) x) = x
  simpa only [neg_neg] using rotate_cancel (-offset t b) x

@[simp] theorem y_coord (t : Phase) (b : Bool) (y : PPair) :
    (sectionY t b y).val.2 = y := rfl

theorem y_split {t : Phase} (p : Surface (central t)) (hp : Free t p.val.2) :
    ∃ b, sectionY t b p.val.2 = p := by
  rcases (components t _ _).1 p.property with he | he | ⟨i,h₁,h₂⟩
  · exact ⟨false,Subtype.ext (Prod.ext ((rotate_zero _).trans he.symm) rfl)⟩
  · exact ⟨true,Subtype.ext (Prod.ext he.symm rfl)⟩
  · exact (hp i (h₁.symm.trans h₂)).elim

theorem y_distinct {t : Phase} {y : PPair} (hy : Free t y) :
    sectionY t false y ≠ sectionY t true y := by
  intro he
  apply hy 0
  have hh : rotate 0 y = rotate t y := congrArg (fun p => p.val.1) he
  rw [rotate_zero] at hh
  exact congrFun hh 0

@[fun_prop] theorem sectionY_cont (t : Phase) (b : Bool) : Continuous (sectionY t b) :=
  ((rotate_cont.comp (continuous_const.prodMk continuous_id)).prodMk continuous_id).subtype_mk _

@[fun_prop] theorem sectionX_cont (t : Phase) (b : Bool) : Continuous (sectionX t b) :=
  (sectionY_cont t b).comp (rotate_cont.comp (continuous_const.prodMk continuous_id))

end K3HermanRings.Central
end
