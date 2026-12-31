module

public import K3HermanRings.Elimination.Detector
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic

/-!
# A uniform smoothing pencil

It is enough that the central family be continuous. We work in the
polynomial ring over the continuous functions of the phase. Its trailing
degree finds the first transverse coefficient that is nonzero somewhere.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Penteract

open Polynomial Filter
open scoped Topology

variable {Y : Type} [TopologicalSpace Y]

def pencil (c : Y → Param) (v : Param) (l : ℝ) (x : Y) : Param := c x + l • v

def testAt (x : Y) (l : ℝ) : Polynomial C(Y,ℝ) →ₐ[ℝ] ℝ :=
  eval₂AlgHom (ContinuousMap.evalAlgHom ℝ ℝ x) l (fun _ => Commute.all _ _)

@[simp] theorem testAt_C (x : Y) (l : ℝ) (f : C(Y,ℝ)) : testAt x l (C f) = f x :=
  eval₂_C _ _

@[simp] theorem testAt_X (x : Y) (l : ℝ) : testAt x l X = l := eval₂_X _ _

theorem testAt_zero (x : Y) (p : Polynomial C(Y,ℝ)) : testAt x 0 p = p.coeff 0 x :=
  eval₂_at_zero _

theorem continuous_testAt (p : Polynomial C(Y,ℝ)) :
    Continuous (fun z : ℝ × Y => testAt z.2 z.1 p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, testAt_C, testAt_X]
    exact (a.continuous.comp continuous_snd).mul (continuous_fst.pow _)

theorem lift_pencil {c : Y → Param} (hc : Continuous c) (v : Param) (p : Detector) :
    ∃ Q : Polynomial C(Y,ℝ), ∀ x l, testAt x l Q = MvPolynomial.eval (pencil c v l x) p := by
  let F : Word → Polynomial C(Y,ℝ) := fun w =>
    C ⟨fun x => c x w, (continuous_apply w).comp hc⟩ + X * C (ContinuousMap.const Y (v w))
  refine ⟨MvPolynomial.aeval F p,fun x l => ?_⟩
  have h : (testAt x l).comp (MvPolynomial.aeval (R := ℝ) F) =
      MvPolynomial.aeval (pencil c v l x) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [F,pencil]
    exact mul_comm _ _
  rw [← AlgHom.comp_apply, h, MvPolynomial.aeval_eq_eval]

theorem first_term {Q : Polynomial C(Y,ℝ)} (hQ : Q ≠ 0) :
    ∃ k : ℕ, ∃ R : Polynomial C(Y,ℝ), Q = X ^ k * R ∧ ∃ x, testAt x 0 R ≠ 0 := by
  obtain ⟨R,hR⟩ := (X_pow_dvd_iff (f := Q) (n := Q.natTrailingDegree)).mpr
    (fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h)
  have hn : R.coeff 0 ≠ 0 := by
    have h : Q.coeff Q.natTrailingDegree ≠ 0 := trailingCoeff_ne_zero.mpr hQ
    have he : R.coeff 0 = Q.coeff Q.natTrailingDegree := by
      simpa only [zero_add, add_zero, ← hR] using (coeff_X_pow_mul R Q.natTrailingDegree 0).symm
    rwa [he]
  refine ⟨Q.natTrailingDegree,R,hR,?_⟩
  by_contra! hh
  apply hn
  ext x
  rw [← testAt_zero, hh]
  rfl

theorem uniform_pencil {c : Y → Param} (hc : Continuous c) (x₀ : Y) (hx : ¬ Good (c x₀)) :
    ∃ v : Param, v ≠ 0 ∧ ∃ x : Y,
      ∀ᶠ z : ℝ × Y in 𝓝 (0,x), z.1 ≠ 0 → Good (pencil c v z.1 z.2) := by
  obtain ⟨p,hp,hgood⟩ := Elimination.exact_detector
  obtain ⟨s,hs⟩ := exists_nonvanishing hp
  let v := s - c x₀
  have hv : v ≠ 0 := sub_ne_zero.mpr fun h => hx (h ▸ (hgood s).mp hs)
  obtain ⟨Q,hQ⟩ := lift_pencil hc v p
  have hneq : Q ≠ 0 := by
    intro h
    have he := hQ x₀ 1
    rw [h,map_zero,show pencil c v 1 x₀ = s by simp [pencil,v]] at he
    exact hs he.symm
  obtain ⟨k,R,he,x,hR⟩ := first_term hneq
  refine ⟨v,hv,x,?_⟩
  filter_upwards [(continuous_testAt R).continuousAt.eventually_ne
    (show testAt x 0 R ≠ 0 from hR)] with z hz
  intro hn
  apply (hgood _).mp
  rw [← hQ,he,map_mul,map_pow,testAt_X]
  exact mul_ne_zero (pow_ne_zero _ hn) hz

end K3HermanRings.Penteract
end
