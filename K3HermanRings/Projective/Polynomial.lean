module

public import K3HermanRings.Projective.Surface
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic

/-!
# Real polynomial formulas in eight homogeneous coordinates

The inductive predicate is closed under substitution. Each formula
comes with a genuine multivariate polynomial over ℝ.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Projective

open Model

abbrev Lift := VPair × VPair

inductive Poly : (Lift → ℂ) → Prop
  | const (a : ℝ) : Poly (fun _ => a)
  | fst (i j : Digit) : Poly (fun u => u.1 i j)
  | snd (i j : Digit) : Poly (fun u => u.2 i j)
  | add {f g} : Poly f → Poly g → Poly (fun u => f u + g u)
  | sub {f g} : Poly f → Poly g → Poly (fun u => f u - g u)
  | mul {f g} : Poly f → Poly g → Poly (fun u => f u * g u)

def PolyVec (f : Lift → Vec) := ∀ i, Poly (fun u => f u i)
def PolyPair (f : Lift → VPair) := ∀ i, PolyVec (fun u => f u i)
def PolyMap (f : Lift → Lift) := PolyPair (fun u => (f u).1) ∧ PolyPair (fun u => (f u).2)

def coordinates (u : Lift) (i : Bool × Digit × Digit) : ℂ :=
  if i.1 then u.1 i.2.1 i.2.2 else u.2 i.2.1 i.2.2

variable {f g : Lift → ℂ} {F G : Lift → Lift}

theorem Poly.polynomial (h : Poly f) :
    ∃ p : MvPolynomial (Bool × Digit × Digit) ℝ, ∀ u, MvPolynomial.aeval (coordinates u) p = f u := by
  induction h with
  | const a => exact ⟨MvPolynomial.C a,by simp⟩
  | fst i j => exact ⟨MvPolynomial.X (true,i,j),by simp [coordinates]⟩
  | snd i j => exact ⟨MvPolynomial.X (false,i,j),by simp [coordinates]⟩
  | add _ _ h k =>
    obtain ⟨p,hp⟩ := h
    obtain ⟨q,hq⟩ := k
    exact ⟨p+q,fun u => by rw [map_add,hp,hq]⟩
  | sub _ _ h k =>
    obtain ⟨p,hp⟩ := h
    obtain ⟨q,hq⟩ := k
    exact ⟨p-q,fun u => by rw [map_sub,hp,hq]⟩
  | mul _ _ h k =>
    obtain ⟨p,hp⟩ := h
    obtain ⟨q,hq⟩ := k
    exact ⟨p*q,fun u => by rw [map_mul,hp,hq]⟩

theorem Poly.diff (h : Poly f) : Differentiable ℂ f := by
  induction h <;> fun_prop

theorem Poly.real (h : Poly f) (u : Lift) : f (star u) = star (f u) := by
  induction h <;> simp_all

theorem Poly.comp (h : Poly f) (hF : PolyMap F) : Poly (fun u => f (F u)) := by
  induction h with
  | const a => exact .const _
  | fst i j => exact hF.1 i j
  | snd i j => exact hF.2 i j
  | add _ _ h k => exact h.add k
  | sub _ _ h k => exact h.sub k
  | mul _ _ h k => exact h.mul k

theorem Poly.sum {ι : Type*} (s : Finset ι) {z : ι → Lift → ℂ} (h : ∀ i, Poly (z i)) :
    Poly (fun u => ∑ i ∈ s, z i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Poly.const 0
  | @insert i s hn ih =>
    simp only [Finset.sum_insert hn]
    exact (h i).add ih

theorem PolyVec.det {x y : Lift → Vec} (hx : PolyVec x) (hy : PolyVec y) :
    Poly (fun u => Projective.det (x u) (y u)) :=
  ((hx 0).mul (hy 1)).sub ((hx 1).mul (hy 0))

theorem PolyVec.combine {x y : Lift → Vec} (hx : PolyVec x) (hy : PolyVec y)
    (hf : Poly f) (hg : Poly g) :
    PolyVec (fun u => f u • x u + g u • y u) :=
  fun i => (hf.mul (hx i)).add (hg.mul (hy i))

theorem PolyVec.basis (j : Digit) : PolyVec (fun _ => Model.basis j) := by
  intro i
  by_cases he : i = j
  · simpa [he] using Poly.const 1
  · simpa [he] using Poly.const 0

theorem PolyVec.eqns (s : Param) {x y z w : Lift → Vec}
    (hx : PolyVec x) (hy : PolyVec y) (hz : PolyVec z) (hw : PolyVec w) :
    PolyVec (fun u => K3HermanRings.eqns s ![x u,z u] ![y u,w u]) := by
  intro i
  simp only [eqns_formula,Matrix.cons_val_zero,Matrix.cons_val_one]
  apply Poly.sum
  intro k
  exact (Poly.const (s k)).mul
    (((((hx _).mul (hy _)).mul (hz _)).mul (hw _)).mul (PolyVec.basis i _))

theorem PolyMap.comp (h : PolyMap F) (k : PolyMap G) : PolyMap (F ∘ G) :=
  ⟨fun i j => (h.1 i j).comp k,fun i j => (h.2 i j).comp k⟩

theorem PolyMap.diff (h : PolyMap F) : Differentiable ℂ F := by
  exact (differentiable_pi.mpr (fun i => differentiable_pi.mpr (fun j => (h.1 i j).diff))).prodMk
    (differentiable_pi.mpr (fun i => differentiable_pi.mpr (fun j => (h.2 i j).diff)))

theorem PolyMap.real (h : PolyMap F) (u : Lift) : F (star u) = star (F u) :=
  Prod.ext (funext fun i => funext fun j => (h.1 i j).real u)
    (funext fun i => funext fun j => (h.2 i j).real u)

theorem swap_poly : PolyMap Prod.swap := ⟨Poly.snd,Poly.fst⟩
theorem id_poly : PolyMap id := ⟨Poly.fst,Poly.snd⟩

end K3HermanRings.Projective
end
