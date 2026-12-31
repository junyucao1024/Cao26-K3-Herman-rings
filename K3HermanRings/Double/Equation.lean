module

public import K3HermanRings.Double.Charts
public import K3HermanRings.Cech.Affine
import Mathlib.Tactic

/-! # Closed affine models of the charts -/

@[expose] public noncomputable section

namespace K3HermanRings.Double

open Projective Geometry Cover Model Penteract Deck Intersection Set Filter Cech MvPolynomial
open scoped Topology

variable {s : Param} {p : Surface s} {e b : Indices}

abbrev Vars := Option Digit
abbrev R := Poly Vars

def branch {σ : Type} (s : Param) (e : Indices) (y : Digit → Poly σ) : Poly σ :=
  let M := block s e 1 1 y
  M.linear^2 - 4 * M.constant * M.leading

theorem branch_eval {σ : Type} (x : σ → ℂ) (s : Param) (e : Indices) (y : Digit → Poly σ) :
    aeval x (branch s e y) = branchValue s (fixed e (aeval x ∘ y)) := by
  let f := (aeval (R := ℂ) x).restrictScalars ℝ
  have hb := map_block f s e 1 1 y
  have he := congrArg (fun B : Block ℂ => B.linear^2 - 4 * B.constant * B.leading) hb
  simp only [Block.change_linear,Block.change_constant,Block.change_leading] at he
  rw [branch,map_sub,map_pow,map_mul,map_mul,map_ofNat]
  exact he

def xyz (e : Indices) (p : Surface s) : Vars → ℂ
  | none => W e p
  | some i => Y e p i

def eqn (s : Param) (e : Indices) : R := X none ^ 2 - branch s e (fun i => X (some i))

theorem eqn_eval (s : Param) (e : Indices) (x : Vars → ℂ) :
    aeval x (eqn s e) = x none ^ 2 - branchValue s (fixed e (x ∘ some)) := by
  simp only [eqn,map_sub,map_pow,aeval_X,branch_eval,Function.comp_def]

def chart (h : Good s) (e : Indices) : Affine (Surface s) Vars where
  carrier := U s e
  coord := xyz e
  closed := by
    intro x hx
    have hz := hx (eqn s e) fun p hp => by rw [eqn_eval]; exact sub_eq_zero.mpr (relation hp)
    rw [eqn_eval,sub_eq_zero] at hz
    obtain ⟨p,hp,hy,hw⟩ := realize h e _ _ hz
    refine ⟨p,hp,?_⟩
    funext i
    cases i
    · exact hw
    · exact congrFun hy _

variable (h : Good s)

theorem Y_eval (p : Surface s) (i : Digit) : (chart h e).ev p (X (some i)) = Y e p i :=
  aeval_X _ _

theorem W_eval (p : Surface s) : (chart h e).ev p (X none) = W e p :=
  aeval_X _ _

def factor (e b : Indices) (i : Digit) : R := if e i = b i then 1 else X (some i)

def switch (e b : Indices) : R := factor e b 0 * factor e b 1

theorem factor_eval (p : Surface s) (i : Digit) :
    (chart h e).ev p (factor e b i) = denom e b (Y e p) i := by
  unfold factor denom
  split
  · exact map_one _
  · exact Y_eval h _ _

theorem principal (e b : Indices) :
    (chart h e).D (switch e b) = U s e ∩ U s b := by
  ext p
  change p ∈ U s e ∧ (chart h e).ev p _ ≠ 0 ↔ _
  rw [Set.mem_inter_iff,and_congr_right_iff]
  intro hp
  rw [overlap hp,Fin.forall_fin_two,switch,map_mul,factor_eval,factor_eval,mul_ne_zero_iff]

end K3HermanRings.Double
end
