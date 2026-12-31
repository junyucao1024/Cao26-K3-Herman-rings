module

public import K3HermanRings.Geometry.Frame
import Mathlib.Tactic

/-! # The complex differential of the two equations -/

@[expose] public noncomputable section

namespace K3HermanRings.Geometry

open Model Cover Projective Penteract

theorem direction {f : Four → Vec} (hf : Differentiable ℂ f) (z v : Four) (a : Vec)
    (he : ∀ t : ℂ, f (z + t • v) = f z + t • a) : fderiv ℂ f z v = a := by
  have hd : HasDerivAt (fun t : ℂ => z + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℂ)).smul_const v).const_add z)
  have ha : HasDerivAt (fun t : ℂ => f z + t • a) a 0 := by
    simpa using (((hasDerivAt_id' (0:ℂ)).smul_const a).const_add (f z))
  have hh := ((hf _).hasFDerivAt.comp_hasDerivAt 0 hd)
  simp only [Function.comp_def,zero_smul,add_zero,he] at hh
  exact hh.unique ha

theorem spanning {L : Four →L[ℂ] Vec} {u v : Four} (h : det (L u) (L v) ≠ 0) :
    Function.Surjective L := by
  intro w
  obtain ⟨a,b,rfl⟩ := decompose h w
  exact ⟨a • u + b • v,by simp⟩

namespace PairFrame

variable (G : PairFrame)

theorem add_lift (w : Vec) (t : ℂ) (i j : Digit) :
    G.lift (w + t • basis i) j =
    G.lift w j + (t * if j = i then 1 else 0) • G.m j := by
  simp only [lift,Pi.add_apply,Pi.smul_apply,smul_eq_mul,basis_apply,add_smul,add_assoc]

theorem add_zero (w : Vec) (t : ℂ) (F : System) (h : Bilinear F) :
    F (G.lift (w + t • basis 0) 0) (G.lift (w + t • basis 0) 1) =
      F (G.lift w 0) (G.lift w 1) + t • dx F (G.lift w) G.m := by
  simpa [G.add_lift,dx] using h.left 1 t (G.lift w 0) (G.m 0) (G.lift w 1)

theorem add_one (w : Vec) (t : ℂ) (F : System) (h : Bilinear F) :
    F (G.lift (w + t • basis 1) 0) (G.lift (w + t • basis 1) 1) =
      F (G.lift w 0) (G.lift w 1) + t • dz F (G.lift w) G.m := by
  simpa [G.add_lift,dz] using h.right 1 t (G.lift w 0) (G.lift w 1) (G.m 1)

end PairFrame

namespace Frame

variable (F : Frame) (s : Param) (z : Four)

def J := fderiv ℂ (F.sectionAt s) z

theorem first :
    F.J s z (basis 0,0) = dx (pencil s (F.two.lift z.2)) (F.one.lift z.1) F.one.m := by
  apply direction (F.section_diff s)
  intro t
  simp only [sectionAt,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_zero,add_zero]
  exact F.one.add_zero z.1 t _ (pencil_bilinear _ _)

theorem second :
    F.J s z (basis 1,0) = dz (pencil s (F.two.lift z.2)) (F.one.lift z.1) F.one.m := by
  apply direction (F.section_diff s)
  intro t
  simp only [sectionAt,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_zero,add_zero]
  exact F.one.add_one z.1 t _ (pencil_bilinear _ _)

theorem third :
    F.J s z (0,basis 0) = dx (pencil (transpose s) (F.one.lift z.1)) (F.two.lift z.2) F.two.m := by
  apply direction (F.section_diff s)
  intro t
  simp only [sectionAt,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_zero,add_zero]
  rw [← transpose_eqns,← transpose_eqns s (F.two.lift z.2)]
  exact F.two.add_zero z.2 t _ (pencil_bilinear _ _)

theorem fourth :
    F.J s z (0,basis 1) = dz (pencil (transpose s) (F.one.lift z.1)) (F.two.lift z.2) F.two.m := by
  apply direction (F.section_diff s)
  intro t
  simp only [sectionAt,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_zero,add_zero]
  rw [← transpose_eqns,← transpose_eqns s (F.two.lift z.2)]
  exact F.two.add_one z.2 t _ (pencil_bilinear _ _)

variable {s z}

theorem full_rank (h : Good s) (he : F.sectionAt s z = 0) :
    Function.Surjective (F.J s z) := by
  have hm := two_columns h (F.one.valid z.1) (F.two.valid z.2) he
    (F.one.trans _) (F.two.trans _)
  rw [← F.first,← F.second,← F.third,← F.fourth] at hm
  rcases hm with a | a | a <;> exact spanning a

theorem all_models (h : Good s) (σ : Equiv.Perm Slot)
    (he : F.sectionAt (relabel s σ) z = 0) :
    Function.Surjective (F.J (relabel s σ) z) := F.full_rank (h.relabel σ) he

end Frame
end K3HermanRings.Geometry
end
