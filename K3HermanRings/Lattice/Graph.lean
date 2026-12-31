module

public import K3HermanRings.Lattice.Degree
public import K3HermanRings.Dynamics.RealEntropy
import Mathlib.Tactic

/-! # Mass of a finite orbit graph -/

@[expose] public noncomputable section

namespace K3HermanRings.Lattice

open Intersection Pencil Penteract Deck Projective MeasureTheory Volume
open scoped Real

variable {s : Param} (h : Good s)

def graphPencils (h : Good s) (n : ℕ) (a : Fin n × Ax) :=
  shift h (a.1.val : ℤ) (H s a.2)

theorem graph_apply (n : ℕ) (a : Fin n × Ax) (p) :
    graphPencils h n a p = H s a.2 ((T h)^[a.1.val] p) := by
  rw [graphPencils,shift_apply,iterate_nat]

def content {ι : Type} [Fintype ι] (h : Good s) (P : ι → Pencil s) (p) :=
  ∑ i, ∑ j, mixed h (P i) (P j) p

variable {ι : Type} [Fintype ι] (P : ι → Pencil s)

theorem content_nonneg (p) : 0 ≤ content h P p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mixed_nonneg _ _ _ _

theorem content_cont : Continuous (content h P) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => mixed_cont _ _ _

theorem content_integral :
    ∫ p, content h P p ∂area h = ∑ i, ∑ j, mass h (P i) (P j) := by
  simp only [content,mass_eq]
  rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _ fun _ _ => mixed_integrable _ _ _)]
  exact Finset.sum_congr rfl fun _ _ => integral_finsetSum _ fun _ _ => mixed_integrable _ _ _

theorem shift_bound (m n k : ℕ) (hm : m ≤ k) (hn : n ≤ k) (i j : Ax) :
    mass h (shift h m (H s i)) (shift h n (H s j)) ≤ 24 * π^2 * growth^k := by
  have one_side (a b : ℕ) (ha : a ≤ k) (hb : b ≤ a) (u v : Ax) :
      mass h (shift h a (H s u)) (shift h b (H s v)) ≤ 24 * π^2 * growth^k := by
    have he : mass h (shift h a (H s u)) (shift h b (H s v)) = entry h (H s v) (a-b) u := by
      rw [← mass_shift h _ _ (-(b:ℤ)),← shift_add,← shift_add,add_neg_cancel,shift_zero,
        entry,Nat.cast_sub hb,sub_eq_add_neg]
    rw [he]
    have ep (x y) : 0 ≤ entry h (H s y) (a-b) x := mass_nonneg _ _ _
    have hh : entry h (H s v) (a-b) u ≤ row h (H s v) (a-b) :=
      Finset.single_le_sum (f := entry h _ _) (fun _ _ => ep _ _) (Finset.mem_univ u)
    have hh' : row h (H s v) (a-b) ≤ degree h (a-b) :=
      Finset.single_le_sum (f := fun y => row h (H s y) (a-b))
        (fun _ _ => Finset.sum_nonneg fun _ _ => ep _ _) (Finset.mem_univ v)
    exact hh.trans (hh'.trans ((degree_le h _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ large.le (by omega)) (by positivity))))
  rcases le_total n m with hl|hl
  · exact one_side m n hm hl i j
  · rw [mass_symm]
    exact one_side n m hn hl j i

theorem graph_mass (n : ℕ) :
    ∫ p, content h (graphPencils h n) p ∂area h ≤ (4 * (n:ℝ))^2 * (24 * π^2 * growth^n) := by
  rw [content_integral]
  apply le_trans (b := ∑ _ : Fin n × Ax, ∑ _ : Fin n × Ax, 24 * π^2 * growth^n)
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      shift_bound h _ _ n (i.1.isLt.le) (j.1.isLt.le) _ _
  · simp [Ax]
    exact le_of_eq (by ring)

end K3HermanRings.Lattice
end
