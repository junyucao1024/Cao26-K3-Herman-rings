module

public import K3HermanRings.Elimination.Open
public import K3HermanRings.Segre.Multi
import Mathlib.Tactic

/-! # Projective elimination for linear sections of the Segre cone -/

@[expose] public noncomputable section

namespace K3HermanRings.Elimination

open Penteract MvPolynomial Set
open scoped Topology Real



open Segre.Multi Function

structure Row where
  c : Word → ℂ
  u : Word → Word

def linear (r : Row) (s : V) : P := ∑ i, s i • (C (r.c i) * X (r.u i))

def minor (a b : Word) (i : Slot) (_s : V) : P :=
  X a * X b - X (update a i (b i)) * X (update b i (a i))

def system (R : Set Row) : Set (V → P) :=
  {f | (∃ a b i, f = minor a b i) ∨ (∃ r ∈ R, f = linear r)}

theorem allowed (R : Set Row) : Allowed (system R) := by
  rintro _ (⟨a,b,i,rfl⟩|⟨r,_,rfl⟩)
  · refine ⟨Affine.const _,fun _ => ⟨2,?_⟩⟩
    exact ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)).sub
      ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))
  · refine ⟨⟨0,fun i => C (r.c i) * X (r.u i),fun _ => (zero_add _).symm⟩,fun s => ⟨1,?_⟩⟩
    exact (forms 1).sum_mem fun _ _ =>
      (forms 1).smul_mem _ (isHomogeneous_C_mul_X _ _)

theorem eval_linear (r : Row) (s y : V) : eval y (linear r s) =
    ∑ w, s w * (r.c w * y (r.u w)) := by
  simp [linear,Algebra.smul_def,algebraMap_eq]

theorem eval_scale (r : Row) (s y : V) (a : ℂ) :
    eval (a • y) (linear r s) = a * eval y (linear r s) := by
  rw [eval_linear,eval_linear,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply,smul_eq_mul]
  ring

def Excludes (R : Set Row) (s : V) :=
  ¬ ∃ u : Five ℂ, Penteract.Proper u ∧ ∀ r ∈ R, eval (pure u) (linear r s) = 0

theorem excludes (R : Set Row) (s : V) : EmptyAt (system R) s ↔ Excludes R s := by
  constructor
  · rintro h ⟨u,hu,he⟩
    apply pure_ne hu
    refine h _ ?_
    rintro _ (⟨a,b,i,rfl⟩|⟨r,hr,rfl⟩)
    · simp only [minor,map_sub,map_mul,eval_X,sub_eq_zero]
      exact pure_minors u a b i
    exact he r hr
  intro h y hy
  by_contra hn
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hn
  have hm : minors y := by
    intro u v i
    have hh := hy (minor u v i) (Or.inl ⟨u,v,i,rfl⟩)
    simpa only [slice,minor,map_sub,map_mul,eval_X,sub_eq_zero] using hh
  refine h ⟨slice y a,recover_factors ha,fun r hr => ?_⟩
  rw [reconstruct hm ha 4 (by simp [Slot]),eval_scale,
    hy (linear r) (Or.inr ⟨r,hr,rfl⟩),mul_zero]

theorem eliminate (R : Set Row) {s : Param} (hs : Excludes R (baseChange s)) :
    ∃ p : Detector, eval s p ≠ 0 ∧ ∀ t, eval t p ≠ 0 → Excludes R (baseChange t) := by
  obtain ⟨p,hp,he⟩ := real_principal (allowed R) ((excludes _ _).mpr hs)
  exact ⟨p,hp,fun t ht => (excludes _ _).mp (he t ht)⟩

end K3HermanRings.Elimination
end
