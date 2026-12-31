module

public import K3HermanRings.Orbit.Upper
import Mathlib.Tactic

/-!
# Sublevel sets of a fixed number of polynomials on a disk

Assign each point to a nearest root among all the polynomials.
We include the center of the original disk as an extra candidate.
A point farthest from its assigned root then controls the polynomial
on a doubled disk by the product formula.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Reparam

open Metric Set Polynomial Filter K3HermanRings.Lattice
open scoped Topology

structure Disk where
  c : ℂ
  r : ℝ
  pos : 0 < r

def Disk.inner (D : Disk) := closedBall D.c D.r
def Disk.outer (D : Disk) := closedBall D.c (2 * D.r)

def unit : Disk := ⟨0,1,one_pos⟩

def allowance (d : ℕ) : ℝ := 1 + 2 * 4^d

theorem allowance_pos (d) : 1 < allowance d := by unfold allowance; exact lt_add_of_pos_right _ (by positivity)

theorem factor_bound (z w : ℂ) (s : Multiset ℂ)
    (h : ∀ a ∈ s, dist z a ≤ 4 * dist w a) :
    ‖(s.map (fun a => z - a)).prod‖ ≤ 4^s.card * ‖(s.map (fun a => w - a)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    rw [dist_eq_norm,dist_eq_norm] at ha
    simp only [Multiset.map_cons,Multiset.prod_cons,norm_mul,Multiset.card_cons,pow_succ]
    exact (mul_le_mul ha (ih fun b hb => h _ (Multiset.mem_cons_of_mem hb))
      (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem compare {z w : ℂ} {d : ℕ} (p : ℂ[X]) (hd : p.natDegree ≤ d)
    (h : ∀ a ∈ p.roots, dist z a ≤ 4 * dist w a) :
    ‖p.eval z‖ ≤ 4^d * ‖p.eval w‖ := by
  have hs := IsAlgClosed.splits p
  rw [hs.eval_eq_prod_roots,hs.eval_eq_prod_roots,norm_mul,norm_mul,mul_left_comm (4^d)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (factor_bound _ _ _ h).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) ((card_roots' p).trans hd)) (norm_nonneg _))

open Classical in
def candidates (P : Ax → ℂ[X]) (x : ℂ) :=
  insert x (Finset.univ.biUnion fun i => (P i).roots.toFinset)

variable {P : Ax → ℂ[X]} {x a : ℂ} {d : ℕ} {r δ : ℝ}

theorem center_candidate (P : Ax → ℂ[X]) (x) : x ∈ candidates P x := by
  classical
  simp [candidates]

theorem root_candidate {i : Ax} (ha : a ∈ (P i).roots) (x) : a ∈ candidates P x := by
  classical
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_univ _,Multiset.mem_toFinset.mpr ha⟩)

theorem count_candidates (hd : ∀ i, (P i).natDegree ≤ d) (x) :
    (candidates P x).card ≤ 4 * d + 1 := by
  classical
  unfold candidates
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right
  exact (Finset.card_biUnion_le_card_mul _ _ d fun i _ =>
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hd i))).trans_eq
    (by simp [Ax])

def cell (P : Ax → ℂ[X]) (x a : ℂ) (r δ : ℝ) :=
  closedBall x r ∩ {z | (∀ i, ‖(P i).eval z‖ ≤ 2*δ) ∧
    ∀ b ∈ candidates P x, dist z a ≤ dist z b}

theorem compact_cell (P : Ax → ℂ[X]) (x a : ℂ) (r δ : ℝ) : IsCompact (cell P x a r δ) := by
  apply (isCompact_closedBall _ _).inter_right
  simp only [ofPred_and,ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun i =>
    isClosed_le (P i).continuous.norm continuous_const) ?_
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le
    (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

theorem assigned {z : ℂ} (hz : z ∈ closedBall x r) (hp : ∀ i, ‖(P i).eval z‖ ≤ 2*δ) :
    ∃ a ∈ candidates P x, z ∈ cell P x a r δ := by
  obtain ⟨a,ha,h⟩ := (candidates P x).exists_min_image (dist z) ⟨x,center_candidate _ _⟩
  exact ⟨a,ha,hz,hp,h⟩

end K3HermanRings.Reparam
end
