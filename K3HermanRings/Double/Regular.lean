module

public import K3HermanRings.Double.Equation
public import K3HermanRings.Cech.Transfer
import Mathlib.Tactic

/-! # Regular functions and the Zariski topology -/

@[expose] public noncomputable section

namespace K3HermanRings.Double

open Projective Geometry Cover Model Penteract Deck Intersection Set Filter Cech MvPolynomial
open scoped Topology

variable {s : Param} {p : Surface s} {e b : Indices}

open Cech.Affine

variable (h : Good s)

def ZOpen (h : Good s) (V : Set (Surface s)) := ∀ e, (chart h e).Open V

def Regular (h : Good s) (f : Surface s → ℂ) (V : Set (Surface s)) :=
  ∀ e, (chart h e).Reg f V

theorem ZOpen.chart (b : Indices) : ZOpen h (U s b) := by
  intro e
  have he := Open.principal (Double.chart h e) (switch e b)
  rw [principal,inter_comm] at he
  exact he.rel

theorem regY (e : Indices) (i : Digit) (V : Set (Surface s)) :
    (chart h e).Reg (fun x => Y e x i) V :=
  (Reg.poly _ (X (some i)) V).congr (fun _ _ _ => Y_eval h _ i)

theorem regW (e : Indices) (V : Set (Surface s)) : (chart h e).Reg (W e) V :=
  (Reg.poly _ (X none) V).congr (fun _ _ _ => W_eval h _)

theorem changes (e b : Indices) (j : Vars) :
    (chart h e).Reg (fun p => (chart h b).coord p j) (U s b) := by
  cases j with
  | some i =>
    change (chart h e).Reg (fun p => Y b p i) _
    by_cases hi : e i = b i
    · exact (regY h e i _).congr fun x _ _ => by rw [Y_change e b,ite_eq_left hi]
    apply ((regY h e i _).inv _).congr
    · intro x _ _; rw [Y_change e b,ite_eq_right hi]
    intro x hx hb
    simpa only [denom,ite_eq_right hi] using (overlap hx).mp hb i
  | none =>
    have hr (i : Digit) : (chart h e).Reg (fun x => (denom e b (Y e x) i)⁻¹) (U s b) :=
      ((Reg.poly (chart h e) (factor e b i) _).congr
        (fun x _ _ => factor_eval h x i)).inv (fun _ hx hb => (overlap hx).mp hb i)
    exact ((((hr 0).mul (hr 1)).pow 2).mul (regW h e _)).congr
      fun _ hx hb => (W_change hx hb).symm

variable {V V' : Set (Surface s)} {f g : Surface s → ℂ}

theorem extend (hr : (chart h e).Reg f V) : Regular h f (V ∩ U s e) :=
  fun b => transfer (ZOpen.chart h e b) (changes h b e) hr

theorem regular_chart (hr : (chart h e).Reg f (U s e)) : Regular h f (U s e) := by
  simpa only [inter_self] using extend h hr

theorem Regular.Y (e : Indices) (i : Digit) : Regular h (fun p => Double.Y e p i) (U s e) :=
  regular_chart h (regY h e i _)

theorem Regular.W (e : Indices) : Regular h (Double.W e) (U s e) :=
  regular_chart h (regW h e _)

variable {h}

theorem Regular.mono (hr : Regular h f V) (hs : V' ⊆ V) : Regular h f V' :=
  fun i => (hr i).mono hs

theorem Regular.add (hf : Regular h f V) (hg : Regular h g V) :
    Regular h (fun x => f x + g x) V := fun i => (hf i).add (hg i)

theorem Regular.sub (hf : Regular h f V) (hg : Regular h g V) :
    Regular h (fun x => f x - g x) V := fun i => (hf i).sub (hg i)

theorem Regular.local (hl : ∀ x ∈ V, ∃ V', ZOpen h V' ∧ x ∈ V' ∧
    ∃ g, Regular h g (V ∩ V') ∧ EqOn g f (V ∩ V')) : Regular h f V := by
  intro e
  apply Reg.local
  intro x _ hx
  obtain ⟨W,ho,hw,g,hg,he⟩ := hl x hx
  exact ⟨W,ho e,hw,(hg e).congr fun _ _ hy => he hy⟩

end K3HermanRings.Double
end
