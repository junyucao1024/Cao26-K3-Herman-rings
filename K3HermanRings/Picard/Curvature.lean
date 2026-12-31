module

public import K3HermanRings.Picard.Hermitian
import Mathlib.Tactic

/-! # Curvature of a line bundle and independence of local frames -/

@[expose] public noncomputable section

namespace K3HermanRings.Picard

open Projective Geometry Cover Model Penteract Deck Intersection Pencil Set Filter Calculus MeasureTheory
  K3HermanRings.Lattice Residue Volume
open scoped Topology Real ContDiff

variable {s : Param} {p : Surface s}

open TauCeti Algebraic

namespace Line

variable {ι κ : Type}

def pick (L : Line s ι) (p : Surface s) := (L.cover p).choose

theorem mem (L : Line s ι) (p : Surface s) : p ∈ L.U (L.pick p) := (L.cover p).choose_spec

variable {L : Line s ι} {M : Line s κ} (h : Good s)

def Hermitian.curvature (H : L.Hermitian) : Data s :=
  fun z => lap (H.φ (L.pick (z.j z.x)) ∘ z.j) z.x z.v

include h in
theorem Hermitian.formula (H : L.Hermitian) (z : Probe s) {i} (hi : z.j z.x ∈ L.U i) :
    H.curvature z = lap (H.φ i ∘ z.j) z.x z.v := by
  let j := L.pick (z.j z.x)
  have hj : z.j z.x ∈ L.U j := L.mem _
  have he : (H.φ j ∘ z.j) - (H.φ i ∘ z.j) =ᶠ[𝓝 z.x] L.ratio j i ∘ z.j := by
    filter_upwards [(z.hj.analytic _ z.hx).cont.eventually
      (((L.isOpen h j).inter (L.isOpen h i)).eventually_mem ⟨hj,hi⟩)] with y hy
    exact H.change j i _ hy.1 hy.2
  apply sub_eq_zero.mp
  change lap (H.φ j ∘ z.j) _ _ - _ = _
  rw [← lap_sub (H.cd j z hj) (H.cd i z hi),lap,leviForm_congr_of_eventuallyEq he]
  exact (L.ratio_cd h z hj hi).2

/-- Isomorphism on the common refinement, written in the given local frames. -/
structure Iso (L : Line s ι) (M : Line s κ) where
  a : ι → κ → Surface s → ℂ
  reg : ∀ i j, IsRegular (a i j) (L.U i ∩ M.U j)
  ne : ∀ i j p, p ∈ L.U i → p ∈ M.U j → a i j p ≠ 0
  change : ∀ i j k l p, p ∈ L.U i → p ∈ M.U j → p ∈ L.U k → p ∈ M.U l →
    a i j p * M.g j l p = L.g i k p * a k l p

def Iso.refl (L : Line s ι) : Iso L L :=
  ⟨L.g,L.regular,L.unit,fun i j k l p hi hj hk hl =>
    (L.cocycle i j l p hi hj hl).trans (L.cocycle i k l p hi hk hl).symm⟩

def Iso.logNorm (E : Iso L M) (i j) (p : Surface s) := Real.log (‖E.a i j p‖^2)

theorem Iso.logNorm_eq (E : Iso L M) {i j k l} (hi : p ∈ L.U i) (hj : p ∈ M.U j)
    (hk : p ∈ L.U k) (hl : p ∈ M.U l) :
    E.logNorm i j p + M.ratio j l p = L.ratio i k p + E.logNorm k l p := by
  have he := congrArg (fun z : ℂ => Real.log (‖z‖^2)) (E.change i j k l p hi hj hk hl)
  simp only [norm_mul,mul_pow] at he
  rw [Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr (E.ne _ _ _ hi hj)))
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (M.unit _ _ _ hj hl))),
    Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr (L.unit _ _ _ hi hk)))
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (E.ne _ _ _ hk hl)))] at he
  exact he

include h in
theorem Iso.logNorm_cd (E : Iso L M) (z : Probe s) {i j}
    (hi : z.j z.x ∈ L.U i) (hj : z.j z.x ∈ M.U j) :
    ContDiffAt ℝ 2 (E.logNorm i j ∘ z.j) z.x ∧ lap (E.logNorm i j ∘ z.j) z.x z.v = 0 := by
  have ha := (E.reg i j).hol ((L.isOpen h i).inter (M.isOpen h j))
    (z.hj.analytic _ z.hx) ⟨hi,hj⟩
  have hn := E.ne _ _ _ hi hj
  refine ⟨((ha.contDiffAt.restrict_scalars ℝ).norm_sq ℝ).log
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hn)),?_⟩
  have he : leviForm (E.logNorm i j ∘ z.j) z.x = 0 :=
    leviForm_log_norm_sq_eq_zero ha.contDiffAt hn
  rw [lap,he]
  rfl

end Line

end K3HermanRings.Picard
end
