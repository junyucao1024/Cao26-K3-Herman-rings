module

public import K3HermanRings.Numerals
public import K3HermanRings.Projective.Pair
import Mathlib.Tactic

/-!
# Complex points and the real structure

The topology is the subspace topology from the product of four
projective lines. The two defining equations are evaluated on arbitrary
nonzero representatives.
-/

@[expose] public noncomputable section

open scoped K3HermanRings.Numerals

namespace K3HermanRings

open Projective Model Penteract Filter Set
open scoped Topology

def eqns (s : Param) (x y : VPair) : Vec :=
  equations (baseChange s) (x 0) (y 0) (x 1) (y 1)

def locus (s : Param) : Set Ambient := {p | eqns s (rep p.1) (rep p.2) = 0}

abbrev Surface (s : Param) := ↥(locus s)

variable {s : Param} {x y : VPair}

theorem eqns_formula (s : Param) (x y : VPair) (i : Digit) :
    eqns s x y i = ∑ k : Word, (s k : ℂ) *
      (x 0 (k 0) * y 0 (k 1) * x 1 (k 2) * y 1 (k 3) * basis i (k 4)) :=
  form_eq _ _ _ _ _ _

theorem eqns_scale (s : Param) (x y : VPair) (a b : Vec) :
    eqns s (fun i => a i • x i) (fun i => b i • y i) =
      (a 0 * b 0 * a 1 * b 1) • eqns s x y :=
  equations_scale _ _ _ _ _ _ _ _ _

theorem eqns_star (s : Param) (x y : VPair) : eqns s (star x) (star y) = star (eqns s x y) := by
  funext i
  simp only [eqns_formula,Pi.star_apply,star_sum,star_mul,basis_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  split <;> simp
  ring

@[fun_prop] theorem eqns_cont {X : Type*} [TopologicalSpace X] {f g : X → VPair} (s : Param)
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun z => eqns s (f z) (g z)) := by
  apply continuous_pi
  intro i
  simp only [eqns_formula]
  fun_prop

theorem locus_iff (s : Param) (hx : Valid x) (hy : Valid y) :
    (proj x,proj y) ∈ locus s ↔ eqns s x y = 0 := by
  obtain ⟨a,ha,hx'⟩ := scale_rep hx rfl
  obtain ⟨b,hb,hy'⟩ := scale_rep hy rfl
  change eqns s (rep (proj x)) (rep (proj y)) = 0 ↔ _
  rw [hx',hy',eqns_scale,smul_eq_zero]
  simp [ha,hb]

theorem local_reps (p : Ambient) :
    ∃ f g : Ambient → VPair, ContinuousAt f p ∧ ContinuousAt g p ∧
      ∀ᶠ q in 𝓝 p, Valid (f q) ∧ Valid (g q) ∧ (proj (f q),proj (g q)) = q := by
  obtain ⟨u,hu,h⟩ := local_lift p.1
  obtain ⟨v,hv,k⟩ := local_lift p.2
  refine ⟨u ∘ Prod.fst,v ∘ Prod.snd,hu.comp continuousAt_fst,hv.comp continuousAt_snd,?_⟩
  filter_upwards [continuousAt_fst.tendsto.eventually h,continuousAt_snd.tendsto.eventually k]
    with q hq kq
  exact ⟨hq.1,kq.1,Prod.ext hq.2 kq.2⟩

theorem closed_locus (s : Param) : IsClosed (locus s) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨f,g,hf,hg,h⟩ := local_reps p
  have he : ∀ᶠ q in 𝓝 p, q ∈ locus s ↔ eqns s (f q) (g q) = 0 := by
    filter_upwards [h] with q hq
    have he := locus_iff s hq.1 hq.2.1
    rwa [hq.2.2] at he
  have hn : eqns s (f p) (g p) ≠ 0 := fun hz => hp (he.self_of_nhds.mpr hz)
  have hc : ContinuousAt (fun q => eqns s (f q) (g q)) p :=
    (eqns_cont s continuous_fst continuous_snd).continuousAt.comp (f := fun q => (f q,g q))
      (hf.prodMk_nhds hg)
  filter_upwards [hc.eventually_ne hn,he] with q hq heq
  exact fun h' => hq (heq.mp h')

instance surfaceCompact (s : Param) : CompactSpace (Surface s) :=
  isCompact_iff_compactSpace.mp (closed_locus s).isCompact

def realLocus (s : Param) : Set (Surface s) :=
  {q | conjPair q.val.1 = q.val.1 ∧ conjPair q.val.2 = q.val.2}

theorem closed_real (s : Param) : IsClosed (realLocus s) :=
  (isClosed_eq (conjPair_cont.comp (continuous_subtypeVal.fst)) continuous_subtypeVal.fst).inter
    (isClosed_eq (conjPair_cont.comp (continuous_subtypeVal.snd)) continuous_subtypeVal.snd)

instance realCompact (s : Param) : CompactSpace ↥(realLocus s) :=
  isCompact_iff_compactSpace.mp (closed_real s).isCompact

def realStructure (s : Param) : Surface s ≃ₜ Surface s := by
  let c (p : Surface s) : Surface s := ⟨(conjPair p.val.1,conjPair p.val.2),by
    have h := (locus_iff s (valid_rep p.val.1).star (valid_rep p.val.2).star).mpr
      ((eqns_star _ _ _).trans (by rw [show eqns s _ _ = 0 from p.property,star_zero]))
    rwa [← conjPair_proj (valid_rep _),← conjPair_proj (valid_rep _),proj_rep,proj_rep] at h⟩
  have hi : Function.Involutive c := by
    intro p
    apply Subtype.ext
    exact Prod.ext (conjPair_conjPair _) (conjPair_conjPair _)
  have hc : Continuous c :=
    ((conjPair_cont.comp continuous_subtypeVal.fst).prodMk
      (conjPair_cont.comp continuous_subtypeVal.snd)).subtype_mk _
  exact ⟨⟨c,c,hi,hi⟩,hc,hc⟩

theorem real_iff_fixed (p : Surface s) : p ∈ realLocus s ↔ realStructure s p = p := by
  rw [Subtype.ext_iff,Prod.ext_iff]
  rfl

end K3HermanRings
end
