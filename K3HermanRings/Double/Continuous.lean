module

public import K3HermanRings.Double.Torus
import Mathlib.Tactic

/-! # Continuity and density tests for identities -/

@[expose] public noncomputable section

namespace K3HermanRings.Double

open Projective Geometry Cover Model Penteract Deck Intersection Set Filter Cech MvPolynomial
open scoped Topology

variable {s : Param} {p : Surface s} {e b : Indices}

theorem W_cont (h : Good s) (hp : p ∈ U s e) : ContinuousAt (W e) p := by
  obtain ⟨g,hg,he⟩ := local_lift p.val.1
  let f := fun q : Surface s => g q.val.1
  have hc : ContinuousAt f p := hg.comp (f := fun q : Surface s => q.val.1)
    continuous_subtypeVal.fst.continuousAt
  obtain ⟨m,hm⟩ := transversal he.self_of_nhds.1
  let X : PairFrame := ⟨_,m,hm⟩
  let J (x : VPair × Vec) := jac (pencil s (fixed e x.2)) x.1 m
  have hfix : Continuous (fun y : Vec => fixed e y) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simp only [fixed_eq]
    split <;> fun_prop
  have hj : Continuous J := by
    simp only [J,jac,dx,dz,det,Cover.pencil,eqns_formula,Matrix.cons_val_zero,Matrix.cons_val_one]
    fun_prop
  let d (x : VPair) := det (x 0) (m 0) * det (x 1) (m 1)
  have hd : Continuous d := by unfold d det; fun_prop
  apply (((hj.continuousAt.comp (hc.prodMk_nhds (Y_cont hp)))).div
    (hd.continuousAt.comp hc) X.wt_ne).congr
  filter_upwards [(U_open _ _).eventually_mem hp,
    continuous_subtypeVal.fst.continuousAt.eventually he,hc.eventually (X.event hm)]
    with q hq hq' hq''
  exact (value h (fixed_valid _ _) (read_base hq)
    (X := ⟨_,_,hq''⟩) hq'.2).symm

theorem ev_cont (h : Good s) (hp : p ∈ U s e) (r : R) :
    ContinuousAt (fun q => (chart h e).ev q r) p := by
  have hcoord (j : Vars) : ContinuousAt (fun q => (chart h e).coord q j) p := by
    cases j with
    | none => exact W_cont h hp
    | some i => exact continuousAt_pi.mp (Y_cont hp) i
  unfold Cech.Affine.ev
  induction r using MvPolynomial.induction_on with
  | C c => simp; exact continuousAt_const
  | add a b ha hb => simp only [map_add]; exact ha.add hb
  | mul_X a i ha => simp only [map_mul,aeval_X]; exact ha.mul (hcoord i)

variable {h : Good s} {V : Set (Surface s)} {f g : Surface s → ℂ}

theorem Regular.cont (hf : Regular h f V) (hv : IsOpen V) (hp : p ∈ V) : ContinuousAt f p := by
  obtain ⟨a,ha⟩ := covered p
  obtain ⟨u,v,hn,he⟩ := hf a p ha hp
  apply ((ev_cont h ha u).div (ev_cont h ha v) hn).congr
  filter_upwards [(U_open _ _).eventually_mem ha,hv.eventually_mem hp,(ev_cont h ha v).eventually_ne hn]
    with q hq hq' hv'
  exact (div_eq_iff hv').mpr (he q ⟨hq,hv'⟩ hq').symm

theorem eq_core (hf : Regular h f V) (hg : Regular h g V)
    (hv : IsOpen V) (he : EqOn f g (core s)) : EqOn f g V := by
  intro x hx
  by_contra hn
  have ht := ((hf.cont hv hx).prodMk_nhds (hg.cont hv hx)).eventually
    ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem hn)
  obtain ⟨y,hy,hy'⟩ := ((mem_closure_iff_frequently.mp (core_dense h x)).and_eventually ht).exists
  exact hy' (he hy)

end K3HermanRings.Double
end
