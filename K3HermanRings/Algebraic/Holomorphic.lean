module

public import K3HermanRings.Algebraic.Comparison
import Mathlib.Tactic

/-! # Analyticity of regular functions in the given complex atlas -/

@[expose] public noncomputable section

namespace K3HermanRings.Algebraic

open Projective Geometry Cover Model Penteract Deck Intersection Set Filter Cech MvPolynomial Double
open scoped Topology

variable {s : Param} {p : Surface s} {e b : Indices}

variable {V : Set (Surface s)} {f : Surface s → ℂ} {j : CPhase → Surface s} {x : CPhase}
  {d : Indices}

theorem IsZariskiOpen.open_set (h : Good s) (ho : IsZariskiOpen V) : IsOpen V := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨e,he⟩ := covered p
  obtain ⟨r,hr,hs⟩ := (open_iff h).mp ho e p he hp
  exact mem_of_superset (inter_mem ((U_open _ _).mem_nhds he)
    ((ev_cont h he r).eventually_ne hr.2)) hs

theorem box_isOpen (s : Param) (e d : Indices) : IsOpen (box s e d) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  refine inter_mem ((U_open _ _).mem_nhds hp.1) (eventually_all.mpr fun i => ?_)
  exact (show Continuous (fun q : Surface s => q.val.1 i) by fun_prop).continuousAt.eventually
    (nonvanishing (hp.2 i))

theorem coord_hol (hj : HolAt j x) (hp : j x ∈ box s e d) (i : Axes) :
    AnalyticAt ℂ (fun z => (piece s e d).coord (j z) i) x := by
  cases i with
  | inl i => exact (Pencil.left s i).hol hj (hp.2 i)
  | inr i => exact (Pencil.right s i).hol hj (hp.1 i)

theorem eval_hol (hj : HolAt j x) (hp : j x ∈ box s e d) (r : Cech.Poly Axes) :
    AnalyticAt ℂ (fun z => (piece s e d).ev (j z) r) x := by
  unfold Affine.ev
  induction r using MvPolynomial.induction_on with
  | C c => simp only [aeval_C]; exact analyticAt_const
  | add r t hr ht => simp only [map_add]; exact hr.add ht
  | mul_X r i hr => simp only [map_mul,aeval_X]; exact hr.mul (coord_hol hj hp i)

theorem IsRegular.hol (hr : IsRegular f V) (ho : IsOpen V) (hj : HolAt j x) (hp : j x ∈ V) :
    AnalyticAt ℂ (f ∘ j) x := by
  obtain ⟨e,he⟩ := covered (j x)
  obtain ⟨d,hd⟩ := box_cover he
  obtain ⟨r,t,ht,hf⟩ := hr e d (j x) hd hp
  apply ((eval_hol hj hd r).div (eval_hol hj hd t) ht).congr
  filter_upwards [hj.cont.eventually ((box_isOpen _ _ _).eventually_mem hd),
    hj.cont.eventually (ho.eventually_mem hp),(eval_hol hj hd t).continuousAt.eventually_ne ht]
    with y hy hy' ht'
  exact (div_eq_iff ht').mpr (hf _ ⟨hy,ht'⟩ hy').symm

end K3HermanRings.Algebraic
end
