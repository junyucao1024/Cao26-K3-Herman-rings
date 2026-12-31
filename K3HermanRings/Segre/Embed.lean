module

public import K3HermanRings.Segre.Tensor
import Mathlib.Tactic

/-! # The embedding and its coordinate ratios -/

@[expose] public noncomputable section

namespace K3HermanRings.Segre

open Projective Geometry Cover Model Penteract Deck Intersection Set Filter
open scoped Topology

 

open Topology

instance hausdorff : T2Space P15 := by
  let Q := Projectivization.isOpenQuotientMap_mk' (K := ℂ) (V := Tensor)
  rw [t2Space_iff_of_isOpenQuotientMap Q]
  let E := {z : Tensor // z ≠ 0}
  have he (x y : E) : Projectivization.mk ℂ x.val x.property =
      Projectivization.mk ℂ y.val y.property ↔
      ∀ i j, x.val i * y.val j = y.val i * x.val j := by
    rw [Projectivization.mk_eq_mk_iff']
    constructor
    · rintro ⟨c,hc⟩ i j
      rw [← hc,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
      ring
    intro hm
    obtain ⟨j,hj⟩ := Function.ne_iff.mp y.property
    refine ⟨x.val j / y.val j,?_⟩
    funext i
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,div_eq_iff hj,hm,mul_comm]
  change IsClosed {p : E × E | Projectivization.mk ℂ p.1.val p.1.property =
    Projectivization.mk ℂ p.2.val p.2.property}
  simp only [he,Set.ofPred_forall]
  dsimp only [E]
  apply isClosed_iInter
  intro i
  have hc (i : Index) : Continuous (fun z : E => z.val i) :=
    (continuous_apply i).comp continuous_subtypeVal
  exact isClosed_iInter fun j => isClosed_eq
    (((hc i).comp continuous_fst).mul ((hc j).comp continuous_snd))
    (((hc i).comp continuous_snd).mul ((hc j).comp continuous_fst))

def factors (q : Ambient) : Axis → PLine := ![q.1 0,q.2 0,q.1 1,q.2 1]

def lift (q : Ambient) : Axis → Vec := fun i => (factors q i).rep

theorem factors_ext {q r : Ambient} (he : factors q = factors r) : q = r := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i
    · exact congrFun he 0
    · exact congrFun he 2
  fin_cases i
  · exact congrFun he 1
  · exact congrFun he 3

theorem lift_ne (q : Ambient) (i : Axis) : lift q i ≠ 0 := (factors q i).rep_ne_zero

def embed (q : Ambient) : P15 :=
  Projectivization.mk ℂ (pure (lift q)) (pure_ne (lift_ne q))

theorem via_factors {q : Ambient} {v : Axis → Vec}
    (hv : ∀ i, v i ≠ 0) (hp : ∀ i, point (v i) = factors q i) :
    embed q = Projectivization.mk ℂ (pure v) (pure_ne hv) := by
  choose a ha he using fun i => represents (hv i) (hp i)
  rw [embed,Projectivization.mk_eq_mk_iff']
  refine ⟨∏ i, a i,?_⟩
  funext k
  simp only [lift,Pi.smul_apply,smul_eq_mul,pure,he,Finset.prod_mul_distrib]

theorem recover_point {q : Ambient} {a : Index} (ha : (embed q).rep a ≠ 0) (i : Axis) :
    point (slice (embed q).rep a i) = factors q i := by
  obtain ⟨c,hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ _ (pure_ne (lift_ne q))
  change c • pure (lift q) = (embed q).rep at hc
  have he : slice (embed q).rep a i = (c * rest (lift q) a i) • lift q i := by
    rw [← hc,mul_smul,← slice_val]
    rfl
  have hn : c * rest (lift q) a i ≠ 0 := by
    intro hz
    exact recover_factors ha i (by rw [he,hz,zero_smul])
  rw [he,point_smul hn (lift_ne _ _)]
  exact point_rep _

theorem embed_injective : Function.Injective embed := by
  intro p q he
  obtain ⟨a,ha⟩ := Function.ne_iff.mp (embed p).rep_ne_zero
  refine factors_ext (funext fun i => ?_)
  rw [← recover_point (a := a) ha,he]
  exact recover_point (q := q) (a := a) (he ▸ ha) i

end K3HermanRings.Segre
end
