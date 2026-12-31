module

public import K3HermanRings.Double.Regular
public import K3HermanRings.Cech.Splitting
import Mathlib.Tactic

/-! # Reduction of algebraic H¹ to the four affine squares -/

@[expose] public noncomputable section

namespace K3HermanRings.Double

open Projective Geometry Cover Model Penteract Deck Intersection Set Filter Cech MvPolynomial
open scoped Topology

variable {s : Param} {p : Surface s} {e b : Indices}

variable {ι : Type*}

/-- Every additive Čech 1-cocycle on this cover is a coboundary. -/
def Splits (h : Good s) (V : ι → Set (Surface s)) : Prop :=
  ∀ F : ι → ι → Surface s → ℂ,
    (∀ i j, Regular h (F i j) (V i ∩ V j)) →
    (∀ i j k x, x ∈ V i → x ∈ V j → x ∈ V k → F i j x + F j k x = F i k x) →
    ∃ b : ι → Surface s → ℂ, (∀ i, Regular h (b i) (V i)) ∧
      ∀ i j x, x ∈ V i → x ∈ V j → F i j x = b j x - b i x

theorem reduction (h : Good s) (hs : Splits h (U s)) (V : ι → Set (Surface s))
    (ho : ∀ i, ZOpen h (V i)) (hc : ∀ x, ∃ i, x ∈ V i) : Splits h V := by
  classical
  intro F hr he
  choose c rc ec using fun e => Cech.Affine.split_cover (A := chart h e)
    (U := V) (F := F) (fun i => ho i e) (fun x _ => hc x)
    (fun i j => hr i j e) (fun i j k x _ => he i j k x)
  have reg (a : Indices) (i : ι) : Regular h (c a i) (V i ∩ U s a) :=
    extend h (rc a i)
  choose k hk using hc
  let d := fun a b x => c b (k x) x - c a (k x) x
  have desc (a b : Indices) (i : ι) (x : Surface s) (ha : x ∈ U s a)
      (hb : x ∈ U s b) (hi : x ∈ V i) :
      d a b x = c b i x - c a i x := by
    unfold d
    linear_combination ec b (k x) i x hb (hk x) hi - ec a (k x) i x ha (hk x) hi
  have rd (a b : Indices) : Regular h (d a b) (U s a ∩ U s b) := by
    apply Regular.local
    intro x _
    refine ⟨V (k x),ho _,hk x,_,((reg b (k x)).mono (V' := U s a ∩ U s b ∩ V (k x))
      (fun _ hy => ⟨hy.2,hy.1.2⟩)).sub
      ((reg a (k x)).mono (fun _ hy => ⟨hy.2,hy.1.1⟩)),?_⟩
    intro y hy
    exact (desc _ _ _ y hy.1.1 hy.1.2 hy.2).symm
  obtain ⟨z,rz,ez⟩ := hs d rd (by intros; unfold d; ring)
  choose t ht using fun x : Surface s => covered x
  let b := fun i x => c (t x) i x - z (t x) x
  have sol (a : Indices) (i : ι) (x : Surface s) (ha : x ∈ U s a) (hi : x ∈ V i) :
      b i x = c a i x - z a x := by
    unfold b
    linear_combination ez a (t x) x ha (ht x) - desc a (t x) i x ha (ht x) hi
  refine ⟨b,?_,?_⟩
  · intro i
    apply Regular.local
    intro x _
    refine ⟨U s (t x),ZOpen.chart h _,ht x,_,(reg (t x) i).sub
      ((rz _).mono inter_subset_right),?_⟩
    exact fun y hy => (sol (t x) i y hy.2 hy.1).symm
  intro i j x hi hj
  unfold b
  rw [sub_sub_sub_cancel_right]
  exact ec (t x) i j x (ht x) hi hj

end K3HermanRings.Double
end
