module

public import K3HermanRings.Central.Analytic
public import K3HermanRings.Geometry.Jacobian
import Mathlib.Tactic

/-! # Transversality of the real graphs, before smoothing -/

@[expose] public noncomputable section

namespace K3HermanRings.Central

open Projective Model Penteract Graph Set Filter Metric
open scoped Topology Real



open Geometry Cover

theorem lifted_factor (t : Phase) {x y : VPair} (hx : Valid x) (hy : Valid y) (i) :
    bilinear (t i : ℂ) (x i) (y i) = 0 ↔ proj x i = rotate t (proj y) i := by
  rw [rotate_proj _ hy]
  exact ((point_eq (hx i) (move_ne (t i) (hy i))).trans
    ((congrArg (· = 0) (relation (t i) (x i) (y i))).to_iff.trans neg_eq_zero)).symm

theorem transverse_factor (t : Phase) {x y m : VPair} (hx : Valid x) (hy : Valid y)
    (hm : Transverse x m) (he : proj x = rotate t (proj y)) (i) :
    bilinear (t i : ℂ) (m i) (y i) ≠ 0 := by
  have hv : Valid m := fun j hj => hm j (by rw [hj,det_zero_right])
  intro h
  apply hm i
  apply (point_eq (hx i) (hv i)).mp
  exact (congrFun he i).trans ((lifted_factor t hv hy i).mp h).symm

theorem transverse_graph {t : Phase} {x y m : VPair} (hx : Valid x) (hy : Valid y)
    (hm : Transverse x m) (he : eqns (central t) x y = 0) (hf : Free t (proj y)) :
    det (dx (Cover.pencil (central t) y) x m) (dz (Cover.pencil (central t) y) x m) ≠ 0 := by
  have hz (i) : bilinear (0:ℂ) (x i) (y i) = 0 ↔ proj x i = proj y i := by
    simpa using lifted_factor 0 hx hy i
  have hh := (components t _ _).mp ((locus_iff _ hx hy).mpr he)
  simp only [dx,dz,Cover.pencil,eqns,equations_central,det,Matrix.cons_val_zero,Matrix.cons_val_one]
  rcases hh with h | h | ⟨i,h₁,h₂⟩
  · have ht (i) : bilinear (t i : ℂ) (x i) (y i) ≠ 0 := by
      rw [Ne,lifted_factor t hx hy,h]; exact hf i
    have hu (i) : bilinear (0:ℂ) (m i) (y i) ≠ 0 := by
      simpa using transverse_factor 0 hx hy hm (h.trans (rotate_zero _).symm) i
    simp [((hz 0).mpr (congrFun h 0)),ht,hu]
  · have ht := transverse_factor t hx hy hm h
    have hu (i) : bilinear (0:ℂ) (x i) (y i) ≠ 0 := by
      rw [Ne,hz,h]; exact (hf i).symm
    simp [((lifted_factor t hx hy 0).mpr (congrFun h 0)),ht,hu]
  exact (hf i (h₁.symm.trans h₂)).elim

theorem regular {t : Phase} (ht : ∀ i, t i ≠ 0) (F : Frame) (z : Four)
    (he : F.sectionAt (central t) z = 0)
    (hr : conjPair (proj (F.two.lift z.2)) = proj (F.two.lift z.2)) :
    Function.Surjective (F.J (central t) z) := by
  apply spanning (u := (basis 0,0)) (v := (basis 1,0))
  rw [F.first,F.second]
  exact transverse_graph (F.one.valid _) (F.two.valid _) (F.one.trans _) he (free_real ht hr)

end K3HermanRings.Central
end
