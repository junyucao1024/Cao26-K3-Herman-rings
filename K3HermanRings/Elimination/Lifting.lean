module

public import K3HermanRings.Elimination.Degree
import Mathlib.Tactic

/-! # Lifting forms in a specialized ideal to affine families -/

@[expose] public noncomputable section

namespace K3HermanRings.Elimination

open Penteract MvPolynomial Set
open scoped Topology Real



variable {E D : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup D] [Module ℂ D]

def Affine (f : V → E) : Prop :=
  ∃ (c : E) (v : Word → E), ∀ s, f s = c + ∑ i, s i • v i

theorem Affine.const (c : E) : Affine (fun _ => c) :=
  ⟨c,fun _ => 0,by simp⟩

theorem Affine.add {f g : V → E} (hf : Affine f) (hg : Affine g) :
    Affine (fun s => f s + g s) := by
  obtain ⟨a,v,hv⟩ := hf
  obtain ⟨b,w,hw⟩ := hg
  exact ⟨a+b,v+w,fun s => by simp only [hv,hw,Pi.add_apply,smul_add,Finset.sum_add_distrib]; abel⟩

theorem Affine.map {f : V → E} (hf : Affine f) (L : E →ₗ[ℂ] D) :
    Affine (fun s => L (f s)) := by
  obtain ⟨c,v,hv⟩ := hf
  exact ⟨L c,L ∘ v,fun s => by simp only [hv,map_add,map_sum,map_smul,Function.comp_apply]⟩

theorem Affine.poly {f : V → ℂ} (hf : Affine f) : ∃ p : P, ∀ s, eval s p = f s := by
  obtain ⟨c,v,hv⟩ := hf
  exact ⟨C c + ∑ i, X i * C (v i),fun s => by simp [hv]⟩

variable {G : Set (V → P)} {s : V}

def Allowed (G : Set (V → P)) :=
  ∀ f ∈ G, Affine f ∧ ∀ s, ∃ n, (f s).IsHomogeneous n

theorem Allowed.lift (hg : Allowed G) {p : P} (hp : p ∈ ideal G s) :
    ∃ f : V → P, Affine f ∧ f s = p ∧ ∀ t, f t ∈ ideal G t := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨f,hf,rfl⟩ := hp
    exact ⟨f,(hg f hf).1,rfl,fun _ => Ideal.subset_span (mem_image_of_mem _ hf)⟩
  | zero => exact ⟨_,Affine.const 0,rfl,fun _ => Ideal.zero_mem _⟩
  | add p q _ _ hp hq =>
    obtain ⟨f,hf,rfl,hf'⟩ := hp
    obtain ⟨g,hg,rfl,hg'⟩ := hq
    exact ⟨_,hf.add hg,rfl,fun _ => Ideal.add_mem _ (hf' _) (hg' _)⟩
  | smul a p _ hp =>
    obtain ⟨f,hf,rfl,he⟩ := hp
    exact ⟨_,hf.map (LinearMap.mul ℂ P a),rfl,fun _ => Ideal.mul_mem_left _ _ (he _)⟩

def project (n : ℕ) : P →ₗ[ℂ] forms n :=
  (homogeneousComponent n).codRestrict _ (homogeneousComponent_mem _)

attribute [local instance] MvPolynomial.gradedAlgebra

theorem Allowed.component (hg : Allowed G) {n : ℕ} (p : forms n) (hp : p.val ∈ ideal G s) :
    ∃ f : V → forms n, Affine f ∧ f s = p ∧ ∀ t, (f t).val ∈ ideal G t := by
  obtain ⟨f,hf,he,hu⟩ := hg.lift hp
  refine ⟨_,hf.map (project n),?_,fun t => ?_⟩
  · rw [he]
    exact Subtype.ext (homogeneousComponent_eq_self p.property)
  apply homogeneousComponent_mem_of_mem _ (hu t)
  refine Ideal.homogeneous_span _ _ ?_
  rintro _ ⟨g,hg',rfl⟩
  exact (hg g hg').2 t

end K3HermanRings.Elimination
end
