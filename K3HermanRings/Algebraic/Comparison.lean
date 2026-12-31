module

public import K3HermanRings.Algebraic.Patch
public import K3HermanRings.Double.Vanishing
import Mathlib.Tactic

/-! # The structure sheaf in the two presentations -/

@[expose] public noncomputable section

namespace K3HermanRings.Algebraic

open Projective Geometry Cover Model Penteract Deck Intersection Set Filter Cech MvPolynomial Double
open scoped Topology

variable {s : Param} {p : Surface s} {e b : Indices}

open Cech.Affine

theorem box_cover (hp : p ∈ U s e) : ∃ d, p ∈ box s e d := by
  obtain ⟨d,y,he⟩ := choose_fixed p.val.1
  exact ⟨d,hp,by rw [← he]; exact (read_fixed _ _).1⟩

theorem box_base (s : Param) (e d : Indices) :
    (piece s e d).Open (U s e) := by
  intro p hp _
  exact ⟨1,by rw [Affine.D_one]; exact hp,by rw [Affine.D_one]; exact fun _ h => h.1⟩

theorem reg_base (s : Param) (e d : Indices) (i : Digit) :
    (piece s e d).Reg (fun p => Y e p i) (U s e) :=
  (Reg.poly _ (X (Sum.inr i)) _).congr (fun _ _ _ => aeval_X _ _)

theorem root_regular (h : Good s) (e d : Indices) :
    (piece s e d).Reg (W e) (U s e) := by
  have hr := reg_base s e d
  have hx : (piece s e d).Reg (fun p => affine (d 0) (p.val.1 0)) (U s e) :=
    (Reg.poly _ (X (Sum.inl 0)) _).congr (fun _ _ _ => aeval_X _ _)
  let x : Vec := basis (d 0)
  let u : Vec := basis (d 0 + 1)
  refine (((polar_reg hr 0 x u).add
    (hx.mul ((Reg.const _ 2 _).mul (quad_reg hr 0 u)))).div (Reg.const _ (det x u) _)
      (fun _ _ _ => basis_pair _)).congr ?_
  exact fun _ hp hu => (Double.formula h hu (hp.2 0)).symm

theorem forward (h : Good s) (e d : Indices) (i : Vars) :
    (piece s e d).Reg (fun p => (chart h e).coord p i) (U s e) := by
  cases i with
  | none => exact root_regular h _ _
  | some j => exact reg_base _ _ _ j

variable (h : Good s) {V : Set (Surface s)} {f : Surface s → ℂ}

theorem open_iff : IsZariskiOpen V ↔ ZOpen h V := by
  constructor
  · intro ho e p hp hu
    obtain ⟨d,hd⟩ := box_cover hp
    obtain ⟨a,ha,hv⟩ := transfer_open (B := piece s e d) (box_open h e d)
      (coords_reg h e d) (ho e d) p hp ⟨hu,hd⟩
    exact ⟨a,ha,hv.trans inter_subset_left⟩
  intro ho e d p hp hu
  obtain ⟨a,ha,hv⟩ := transfer_open (B := chart h e) (box_base s e d)
    (forward h e d) (ho e) p hp ⟨hu,hp.1⟩
  exact ⟨a,ha,hv.trans inter_subset_left⟩

theorem regular_iff : IsRegular f V ↔ Double.Regular h f V := by
  constructor
  · intro hr e
    apply Reg.local
    intro p hp _
    obtain ⟨d,hd⟩ := box_cover hp
    exact ⟨_,box_open h e d,hd,transfer (B := piece s e d)
      (box_open h e d) (coords_reg h e d) (hr e d)⟩
  intro hr e d
  exact Reg.rel ((transfer (B := chart h e) (box_base s e d) (forward h e d)
    (hr e)).mono (fun _ h' => ⟨h'.1,h'.2.1⟩))

/-- The algebraic irregularity criterion directly on the complete intersection. -/
theorem h1_structure (h : Good s) {ι : Type*} (V : ι → Set (Surface s))
    (ho : ∀ i, IsZariskiOpen (V i)) (hc : ∀ x, ∃ i, x ∈ V i)
    (F : ι → ι → Surface s → ℂ)
    (hr : ∀ i j, IsRegular (F i j) (V i ∩ V j))
    (he : ∀ i j k x, x ∈ V i → x ∈ V j → x ∈ V k → F i j x + F j k x = F i k x) :
    ∃ b : ι → Surface s → ℂ, (∀ i, IsRegular (b i) (V i)) ∧
      ∀ i j x, x ∈ V i → x ∈ V j → F i j x = b j x - b i x := by
  obtain ⟨b,hb,hb'⟩ := h1_zero h V (fun i => (open_iff h).mp (ho i)) hc F
    (fun i j => (regular_iff h).mp (hr i j)) he
  exact ⟨b,fun i => (regular_iff h).mpr (hb i),hb'⟩

end K3HermanRings.Algebraic
end
