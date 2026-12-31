module

public import K3HermanRings.Rotation.Domain
public import Mathlib.Topology.CompactOpen
import Mathlib.Tactic

/-!
# Extension of the rotations

On the component containing a linearizing chart the parameter
determines the whole limit by the identity principle. Projection
from a compact space to the torus is a quotient map, so this
identification also gives continuity in the parameter.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Rotation

open Set Filter Function Projective Geometry Penteract
open scoped Topology

variable {s : Param} {U : Set (Surface s)}

structure Action (U : Set (Surface s)) where
  g : TwoTorus → Surface s → Surface s
  domain : IsOpen U
  into : ∀ b, MapsTo (g b) U U
  neutral : ∀ ⦃p⦄, p ∈ U → g 0 p = p
  compose : ∀ b c, ∀ ⦃p⦄, p ∈ U → g b (g c p) = g (b+c) p
  joint : ∀ b, ∀ ⦃p⦄, p ∈ U → ContinuousAt (uncurry g) (b,p)
  hol : ∀ b, HolomorphicOn U (g b)

variable {T : Surface s ≃ₜ Surface s} {a : TwoTorus}
  {j : CPhase → Surface s} {r : ℝ} {p : Surface s}

theorem parameter (hs : Good s) (h : Preserves T) (hj : Linearizes T r a j)
    {g : TwoTorus → Surface s → Surface s} (hg : ∀ b, Limit T a b (g b))
    (hp : p ∈ domain T j) : Continuous (fun b => g b p) := by
  let S := space T a
  have : CompactSpace ↥S := isCompact_iff_compactSpace.mp (space_compact T a)
  let π : ↥S → TwoTorus := fun q => q.val.1
  have hc : Continuous π := continuous_subtypeVal.fst
  have hq := hc.isClosedMap.isQuotientMap hc (show Surjective π from
    fun b => ⟨⟨(b,g b),hg b⟩,rfl⟩)
  apply hq.continuous_iff.mpr
  have he : (fun b => g b p) ∘ π = (fun q : ↥S => q.val.2 p) := by
    funext q
    exact (hg (π q)).unique (g := q.val.2) q.property hs h hj hp
  rw [he]
  exact (continuous_apply p).comp continuous_subtypeVal.snd

def ofLimits (hs : Good s) (h : Preserves T) (hj : Linearizes T r a j)
    {g : TwoTorus → Surface s → Surface s} (hg : ∀ b, Limit T a b (g b)) :
    Action (domain T j) where
  g := g
  domain := domain_open hs _ _
  into b := (hg b).into hs h hj
  neutral _ hp := (hg 0).unique (neutral T a) hs h hj hp
  compose b c _ hp := ((hg b).comp (hg c)).unique (hg _) hs h hj hp
  joint b _ hp := by
    rw [ContinuousAt,nhds_prod_eq]
    exact joint (family_equi (a := a) (domain_sub T j hp) (fun c => ⟨c,hg c⟩))
      ((parameter hs h hj hg hp).tendsto b)
  hol b _ _ hk _ hu hp := (hg b).hol hs h hk hu (domain_sub _ _ hp)

theorem extend {v : Phase} {γ : ℝ} (hs : Good s) (h : Preserves T)
    (hj : Linearizes T r (tor v) j) (ha : DC γ v) (hg : 0 < γ) :
    ∃ A : Action (domain T j), ∀ b, Limit T (tor v) b (A.g b) := by
  choose g hg using projection T ha hg
  exact ⟨ofLimits hs h hj hg,hg⟩

namespace Action

variable (A : Action U)

theorem cont (b : TwoTorus) (hp : p ∈ U) : ContinuousAt (A.g b) p :=
  (A.joint b hp).comp (f := fun q => (b,q)) (continuousAt_const.prodMk_nhds continuousAt_id)

theorem curve (b : TwoTorus) (hp : p ∈ U) : ContinuousAt (fun c => A.g c p) b :=
  (A.joint b hp).comp (f := fun c => (c,p)) (continuousAt_id.prodMk_nhds continuousAt_const)

def homeo (b : TwoTorus) : ↥U ≃ₜ ↥U where
  toFun p := ⟨A.g b p.val,A.into b p.property⟩
  invFun p := ⟨A.g (-b) p.val,A.into (-b) p.property⟩
  left_inv p := Subtype.ext (by
    change A.g (-b) (A.g b p.val) = p.val
    rw [A.compose _ _ p.property,neg_add_cancel,A.neutral p.property])
  right_inv p := Subtype.ext (by
    change A.g b (A.g (-b) p.val) = p.val
    rw [A.compose _ _ p.property,add_neg_cancel,A.neutral p.property])
  continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp
    (show ContinuousOn (A.g b) U from fun _ hp => (A.cont b hp).continuousWithinAt)).subtype_mk _
  continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp
    (show ContinuousOn (A.g (-b)) U from fun _ hp => (A.cont _ hp).continuousWithinAt)).subtype_mk _

def asMap (b : TwoTorus) : C(↥U,↥U) := ⟨A.homeo b,(A.homeo b).continuous⟩

theorem continuous : Continuous A.asMap := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply Continuous.subtype_mk
  exact continuous_iff_continuousAt.mpr fun x =>
    (A.joint x.1 x.2.property).comp (f := fun p : TwoTorus × ↥U => (p.1,p.2.val))
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).continuousAt

end Action

end K3HermanRings.Rotation
end
