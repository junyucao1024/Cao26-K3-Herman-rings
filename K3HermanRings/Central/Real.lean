module

public import K3HermanRings.Central.Sheets
import Mathlib.Tactic

/-! # Global trivializations of the real central fiber over the two bases -/

@[expose] public noncomputable section

namespace K3HermanRings.Central

open Projective Model Penteract Graph Set Filter Metric
open scoped Topology Real



def angular (a : TwoTorus) := dirs (cpx (Function.surjInv surjective_tor a))

@[simp] theorem angular_tor (x : Phase) : angular (tor x) = dirs (cpx x) :=
  (dirs_eq _ _).mpr ((wind_cpx_iff _ _).mpr (Function.surjInv_eq _ _))

@[fun_prop] theorem angular_cont : Continuous angular := by
  rw [(isOpenMap_tor.isQuotientMap continuous_tor surjective_tor).continuous_iff]
  simp only [Function.comp_def,angular_tor]
  exact dirs_cont.comp continuous_cpx

theorem angular_inj : Function.Injective angular := by
  intro x y he
  obtain ⟨x,rfl⟩ := surjective_tor x
  obtain ⟨y,rfl⟩ := surjective_tor y
  rwa [angular_tor,angular_tor,dirs_eq,wind_cpx_iff] at he

@[simp] theorem angular_real (x : TwoTorus) : conjPair (angular x) = angular x :=
  (dirs_real _).mpr ⟨_,rfl⟩

theorem angular_onto {y : PPair} (hy : conjPair y = y) : ∃ x, angular x = y := by
  obtain ⟨a,rfl⟩ := (dirs_real _).mp hy
  exact ⟨_,angular_tor a⟩

theorem angular_move (t : Phase) (z : TwoTorus) :
    rotate t (angular z) = angular (z + tor (frequency t)) := by
  obtain ⟨x,rfl⟩ := surjective_tor z
  rw [angular_tor,rotate_dirs,← cpx_add,← tor_add,angular_tor]

def base : TwoTorus ≃ₜ {y : PPair // conjPair y = y} := by
  let f := fun x => (⟨angular x,angular_real x⟩ : {y : PPair // conjPair y = y})
  have hb : Function.Bijective f := by
    refine ⟨fun _ _ he => angular_inj (congrArg Subtype.val he),?_⟩
    intro y
    obtain ⟨x,hx⟩ := angular_onto y.property
    exact ⟨x,Subtype.ext hx⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb)
    (angular_cont.subtype_mk _)

abbrev RealFiber (t : Phase) := ↥(realLocus (central t))

variable {t : Phase} (ht : ∀ i, t i ≠ 0)

def pointY (t : Phase) (p : Bool × TwoTorus) : RealFiber t :=
  ⟨sectionY t p.1 (angular p.2),rotate_real _ (angular_real _),angular_real _⟩

def atY (ht : ∀ i, t i ≠ 0) : Bool × TwoTorus ≃ₜ RealFiber t := by
  have hb : Function.Bijective (pointY t) := by
    constructor
    · rintro ⟨b,y⟩ ⟨c,z⟩ he
      have hh : sectionY t b (angular y) = sectionY t c (angular z) := congrArg Subtype.val he
      have h : y = z := angular_inj (congrArg (fun p => p.val.2) hh)
      subst z
      have hn := y_distinct (free_real ht (angular_real y))
      cases b <;> cases c
      · rfl
      · exact (hn hh).elim
      · exact (hn hh.symm).elim
      · rfl
    intro p
    obtain ⟨b,hb⟩ := y_split p.val (free_real ht p.property.2)
    obtain ⟨y,hy⟩ := angular_onto p.property.2
    exact ⟨(b,y),Subtype.ext ((congrArg (sectionY t b) hy).trans hb)⟩
  refine Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb) ?_
  refine Continuous.subtype_mk ?_ _
  exact continuous_prod_of_discrete_left.mpr fun b => (sectionY_cont t b).comp angular_cont

def translate (t : Phase) : Bool × TwoTorus ≃ₜ Bool × TwoTorus where
  toFun x := (x.1,x.2 + tor (frequency (offset t x.1)))
  invFun x := (x.1,x.2 - tor (frequency (offset t x.1)))
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add
    ((continuous_of_discreteTopology (f := fun b => tor (frequency (offset t b)))).comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub
    ((continuous_of_discreteTopology (f := fun b => tor (frequency (offset t b)))).comp continuous_fst))

def atX := (translate t).symm.trans (atY ht)

theorem atY_val (b : Bool) (y : TwoTorus) :
    (atY ht (b,y)).val.val =
      (angular (y + tor (frequency (offset t b))),angular y) :=
  Prod.ext (angular_move _ _) rfl

theorem atX_val (b : Bool) (x : TwoTorus) :
    (atX ht (b,x)).val.val =
      (angular x,angular (x - tor (frequency (offset t b)))) := by
  change (atY ht (b,x - tor (frequency (offset t b)))).val.val = _
  rw [atY_val,sub_add_cancel]

end K3HermanRings.Central
end
