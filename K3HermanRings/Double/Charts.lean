module

public import K3HermanRings.Double.Jacobian
public import K3HermanRings.Cover.BaseChart
public import K3HermanRings.Intersection.Pencil
import Mathlib.Tactic

/-! # Four charts over the standard affine squares -/

@[expose] public noncomputable section

namespace K3HermanRings.Double

open Projective Geometry Cover Model Penteract Deck Intersection Set Filter
open scoped Topology

variable {s : Param} {p : Surface s} {e b : Indices}

def U (s : Param) (e : Indices) : Set (Surface s) :=
  {p | ∀ i, (p.val.2 i).rep (e i) ≠ 0}

def Y (e : Indices) (p : Surface s) : Vec := fun i => affine (e i) (p.val.2 i)

def W (e : Indices) (p : Surface s) : ℂ := root p (fixed e (Y e p))

theorem of_base {y : Vec} (hp : p.val.2 = proj (fixed e y)) :
    p ∈ U s e ∧ Y e p = y := by
  have hf (i : Digit) : point (fixed e y i) = p.val.2 i := congrFun hp.symm i
  refine ⟨fun i => (digit_iff (fixed_valid e y i) (hf i)).mpr (by simp [fixed_eq]),?_⟩
  funext i
  rw [Y,affine_eq (fixed_valid e y i) (hf i),fixed_eq,fixed_eq]
  simp

theorem normalized (hp : p ∈ U s e) (i : Digit) :
    fixed e (Y e p) i = normRep (e i) (p.val.2 i) := by
  funext j
  rw [fixed_eq,normRep,Pi.smul_apply,smul_eq_mul,Y,affine,div_eq_inv_mul]
  split
  · rename_i h; subst j; rw [inv_mul_cancel₀ (hp i)]
  · rename_i h
    rw [show e i + 1 = j from (by decide : ∀ k l : Digit, k ≠ l → k+1=l) _ _ h]

theorem read_base (hp : p ∈ U s e) : p.val.2 = proj (fixed e (Y e p)) := by
  funext i
  rw [proj,normalized hp,normRep_eq (hp i)]

theorem covered (p : Surface s) : ∃ e, p ∈ U s e := by
  obtain ⟨e,y,he⟩ := choose_fixed p.val.2
  exact ⟨e,(of_base he.symm).1⟩

theorem relation (hp : p ∈ U s e) : W e p ^ 2 = branchValue s (fixed e (Y e p)) :=
  square (fixed_valid _ _) (read_base hp)

theorem realize (h : Good s) (e : Indices) (y : Vec) (z : ℂ)
    (hz : z ^ 2 = branchValue s (fixed e y)) :
    ∃ p : Surface s, p ∈ U s e ∧ Y e p = y ∧ W e p = z := by
  obtain ⟨p,hp,he⟩ := onto h (fixed_valid e y) hz
  obtain ⟨hu,hy⟩ := of_base hp
  exact ⟨p,hu,hy,by rw [W,hy,he]⟩

theorem injective (h : Good s) {q : Surface s} (hp : p ∈ U s e)
    (hq : q ∈ U s e) (hy : Y e p = Y e q) (hz : W e p = W e q) : p = q := by
  unfold W at hz
  rw [hy] at hz
  exact unique h (fixed_valid _ _) (read_base hq) ((read_base hp).trans (by rw [hy])) hz

theorem on_deck (h : Good s) (hp : p ∈ U s e) : W e (A h p) = -W e p :=
  sign h (fixed_valid _ _) (read_base hp)

theorem U_open (s : Param) (e : Indices) : IsOpen (U s e) := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => eventually_all.mpr fun i => ?_
  exact (show Continuous (fun q : Surface s => q.val.2 i) by fun_prop).continuousAt.eventually
    (nonvanishing (hp i))

theorem Y_cont (hp : p ∈ U s e) : ContinuousAt (Y e) p :=
  continuousAt_pi.mpr fun i => (affine_cont (hp i)).comp (f := fun q : Surface s => q.val.2 i)
    (show Continuous (fun q : Surface s => q.val.2 i) by fun_prop).continuousAt

def denom (e b : Indices) (y : Vec) : Vec := fun i => if e i = b i then 1 else y i

theorem overlap (hp : p ∈ U s e) :
    p ∈ U s b ↔ ∀ i, denom e b (Y e p) i ≠ 0 := by
  apply forall_congr'
  intro i
  have h := congrFun (read_base hp).symm i
  rw [digit_iff (fixed_valid e _ i) h,fixed_eq]
  rfl

theorem Y_change (e b : Indices) (p : Surface s) (i : Digit) :
    Y b p i = if e i = b i then Y e p i else (Y e p i)⁻¹ := by
  split
  · next h => simp [Y,h]
  next h =>
    have hh : ∀ a b : Digit, a ≠ b → b = a + 1 := by decide
    dsimp only [Y,affine]
    rw [hh _ _ h,show e i + 1 + 1 = e i from (by decide : ∀ a : Digit, a+1+1=a) _,
      inv_div]

theorem W_change (hp : p ∈ U s e) (hb : p ∈ U s b) :
    W b p = ((denom e b (Y e p) 0)⁻¹ * (denom e b (Y e p) 1)⁻¹)^2 * W e p := by
  have he : fixed b (Y b p) = fun i => (denom e b (Y e p) i)⁻¹ • fixed e (Y e p) i := by
    funext i
    rw [normalized hb,congrFun (read_base hp) i,proj,normRep_point (show fixed e (Y e p) i (b i) ≠ 0
      from by rw [fixed_eq]; exact (overlap hp).mp hb i),fixed_eq]
    rfl
  rw [W,W,he]
  exact weight p _ (denom e b (Y e p))⁻¹

end K3HermanRings.Double
end
