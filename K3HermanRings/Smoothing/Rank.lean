module

public import K3HermanRings.Smoothing.Analytic
public import K3HermanRings.Central.Rank
import Mathlib.Tactic

/-! # Rank of the equations along all nearby real points, without genericity -/

@[expose] public noncomputable section

namespace K3HermanRings.Smoothing

open Projective Model Penteract Graph Deck Set Filter Metric
open scoped Topology Real



open Geometry Cover

def RegularReal (s : Param) :=
  ∀ q ∈ realLocus s, ∃ F : Frame, F.param 0 = q.val ∧ Function.Surjective (F.J s 0)

def minor (s : Param) (x y m : VPair) :=
  det (dx (Cover.pencil s y) x m) (dz (Cover.pencil s y) x m)

theorem eval_cont :
    Continuous (fun z : Param × VPair × VPair => eqns z.1 z.2.1 z.2.2) := by
  apply continuous_pi
  intro i
  simp only [eqns_formula]
  fun_prop

theorem minor_cont (m : VPair) :
    Continuous (fun z : Param × VPair × VPair => minor z.1 z.2.1 z.2.2 m) := by
  have hc (x : Param × VPair × VPair → VPair) (hx : Continuous x) :
      Continuous (fun z => eqns z.1 (x z) z.2.2) :=
    eval_cont.comp (continuous_fst.prodMk (hx.prodMk continuous_snd.snd))
  refine continuous_det (hc (fun z => ![m 0,z.2.1 1]) ?_) (hc (fun z => ![z.2.1 0,m 1]) ?_)
  all_goals
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop

def point (w : TwoTorus × TwoTorus) : Ambient :=
  (Central.angular w.1,Central.angular w.2)

@[fun_prop] theorem continuous_point : Continuous point :=
  (Central.angular_cont.comp continuous_fst).prodMk (Central.angular_cont.comp continuous_snd)

theorem near_point {t : Phase} (ht : ∀ i, t i ≠ 0) (w : TwoTorus × TwoTorus) :
    ∀ᶠ z : Param × TwoTorus × TwoTorus in 𝓝 (central t,w), point z.2 ∈ locus z.1 →
      ∃ F : Frame, F.param 0 = point z.2 ∧ Function.Surjective (F.J z.1 0) := by
  obtain ⟨X,Y,hx,hy,hxy⟩ := local_reps (point w)
  obtain ⟨hv,hw,he⟩ := hxy.self_of_nhds
  obtain ⟨m,hm⟩ := transversal hv
  have hp : ContinuousAt (fun z : Param × TwoTorus × TwoTorus => point z.2) (central t,w) :=
    continuous_point.continuousAt.comp continuousAt_snd
  let D (z : Param × TwoTorus × TwoTorus) := (z.1,X (point z.2),Y (point z.2))
  have hd : ContinuousAt D (central t,w) :=
    continuousAt_fst.prodMk_nhds ((hx.comp_of_eq hp rfl).prodMk_nhds (hy.comp_of_eq hp rfl))
  have hu : ∀ᶠ z : Param × TwoTorus × TwoTorus in 𝓝 (central t,w),
      eqns z.1 (X (point z.2)) (Y (point z.2)) = 0 →
      minor z.1 (X (point z.2)) (Y (point z.2)) m ≠ 0 := by
    by_cases ha : eqns (central t) (X (point w)) (Y (point w)) = 0
    · have hr : Central.Free t (proj (Y (point w))) := by
        rw [show proj (Y (point w)) = Central.angular w.2 from congrArg Prod.snd he]
        exact Central.free_real ht (Central.angular_real _)
      have hb : minor (central t) (X (point w)) (Y (point w)) m ≠ 0 :=
        Central.transverse_graph hv hw hm ha hr
      exact (((minor_cont m).continuousAt.comp hd).eventually_ne hb).mono fun _ h _ => h
    exact ((eval_cont.continuousAt.comp hd).eventually_ne ha).mono fun _ h h' => (h h').elim
  have ht' := PairFrame.event (⟨_,_,hm⟩ : PairFrame) hm
  filter_upwards [hp.tendsto.eventually hxy,hu,(hx.comp_of_eq hp rfl).tendsto.eventually ht']
    with z hz hd' hm' hs
  obtain ⟨n,hn⟩ := transversal hz.2.1
  have hq := (locus_iff _ hz.1 hz.2.1).mp (hz.2.2.symm ▸ hs)
  let F : Frame := ⟨⟨_,_,hm'⟩,⟨_,_,hn⟩⟩
  refine ⟨F,?_,spanning (u := (basis 0,0)) (v := (basis 1,0)) ?_⟩
  · simp only [Frame.param,Frame.lift,Prod.fst_zero,Prod.snd_zero,PairFrame.lift_zero]
    exact hz.2.2
  rw [F.first,F.second]
  simp only [Prod.fst_zero,Prod.snd_zero,PairFrame.lift_zero]
  exact hd' hq

theorem regular_near {t : Phase} (ht : ∀ i, t i ≠ 0) :
    ∀ᶠ s in 𝓝 (central t), RegularReal s := by
  have he : ∀ᶠ s in 𝓝 (central t), ∀ w ∈ (univ : Set (TwoTorus × TwoTorus)),
      point w ∈ locus s → ∃ F : Frame, F.param 0 = point w ∧ Function.Surjective (F.J s 0) :=
    isCompact_univ.eventually_forall_of_forall_eventually (fun w _ => near_point ht w)
  filter_upwards [he] with s hs q hq
  obtain ⟨x,hx⟩ := Central.angular_onto hq.1
  obtain ⟨y,hy⟩ := Central.angular_onto hq.2
  have hn : point (x,y) = q.val := Prod.ext hx hy
  rw [← hn]
  exact hs _ (mem_univ _) (hn.symm ▸ q.property)

end K3HermanRings.Smoothing
end
