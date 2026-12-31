module

public import K3HermanRings.Numerals
public import K3HermanRings.Cover.Frames
import Mathlib.Tactic

/-! # The defining sections in affine charts of the base -/

@[expose] public noncomputable section

open scoped K3HermanRings.Numerals

namespace K3HermanRings.Cover

open Model Projective Penteract

abbrev Indices := Digit → Digit

variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]

def fixed (e : Indices) (y : PairVec R) (i : Digit) : PairVec R :=
  row (e i) (y i) (e i)

omit [Algebra ℝ R] in
theorem fixed_eq (e : Indices) (y : PairVec R) (i j : Digit) :
    fixed e y i j = if e i = j then 1 else y i := by simp [fixed,row]

theorem fixed_valid (e : Indices) (y : Vec) : Valid (fixed e y) :=
  fun i => rep_ne (i := e i) (by simp [fixed_eq])

theorem choose_fixed (p : PPair) : ∃ e y, proj (fixed e y) = p := by
  choose e he using fun i => Function.ne_iff.mp ((p i).rep_ne_zero)
  let y : Vec := fun i => (p i).rep (1 - e i) / (p i).rep (e i)
  refine ⟨e,y,funext fun i => ?_⟩
  have hh : fixed e y i = normRep (e i) (p i) := by
    funext j
    rw [fixed_eq,normRep,Pi.smul_apply,smul_eq_mul]
    split
    · rename_i h; subst j; rw [inv_mul_cancel₀ (he i)]
    · rename_i h
      have h₁ : ∀ a b : Digit, a ≠ b → 1 - a = b := by decide
      dsimp only [y]
      rw [h₁ _ _ h,div_eq_inv_mul]
  exact (congrArg point hh).trans (normRep_eq (he i))

def sectionPair (s : Param) (e : Indices) (y x z : PairVec R) : PairVec R :=
  equations (fun k => algebraMap ℝ R (s k)) x (fixed e y 0) z (fixed e y 1)

theorem section_apply (s : Param) (e : Indices) (y x z : PairVec R) (i : Digit) :
    sectionPair s e y x z i = ∑ k : Word, algebraMap ℝ R (s k) *
      (x (k 0) * fixed e y 0 (k 1) * z (k 2) * fixed e y 1 (k 3) * basis i (k 4)) :=
  form_eq (fun k => algebraMap ℝ R (s k)) x (fixed e y 0) z (fixed e y 1) (basis i)

theorem map_section (f : R →ₐ[ℝ] S) (s : Param) (e : Indices) (y x z : PairVec R) :
    f ∘ sectionPair s e y x z = sectionPair s e (f ∘ y) (f ∘ x) (f ∘ z) := by
  funext i
  simp only [Function.comp_apply,section_apply,map_sum,map_mul,AlgHom.commutes,fixed_eq,
    basis_apply,apply_ite f,map_zero,map_one]

def block (s : Param) (e : Indices) (i j : Fin 3) (y : PairVec R) : Block R :=
  let F := sectionPair s e y
  ⟨F (originPt i) (originPt j),F (infinityPt i) (originPt j),
   F (originPt i) (infinityPt j),F (infinityPt i) (infinityPt j)⟩

theorem map_block (f : R →ₐ[ℝ] S) (s : Param) (e : Indices) (i j : Fin 3) (y : PairVec R) :
    (block s e i j y).change f.toRingHom = block s e i j (f ∘ y) := by
  have h₀ (i : Fin 3) : f ∘ originPt i = originPt i := map_origin f.toRingHom _
  have h₁ (i : Fin 3) : f ∘ infinityPt i = infinityPt i := map_infinity f.toRingHom _
  simp only [block,Block.change,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    map_section,h₀,h₁]

theorem block_complex (s : Param) (e : Indices) (i j : Fin 3) (y : Vec) :
    block s e i j y = frameBlock (pencil s (fixed e y)) i j := rfl

def combo (i : Fin 3) (r t : R) : PairVec R := r • originPt i + t • infinityPt i

theorem homogeneous_eq (s : Param) (e : Indices) (i j : Fin 3) (y : PairVec R) (r t u v : R) :
    (block s e i j y).homogeneous r t u v =
      sectionPair s e y (combo i r t) (combo j u v) := by
  funext k
  simp only [Block.homogeneous,block,combo,Pi.add_apply,Pi.smul_apply,section_apply,
    smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem patch_at (s : Param) (h : Good s) (e : Indices) (y : Vec) :
    ∃ i j, (block s e i j y).Patch :=
  (pencil_proper h (fixed_valid e y)).frame

end K3HermanRings.Cover
end
