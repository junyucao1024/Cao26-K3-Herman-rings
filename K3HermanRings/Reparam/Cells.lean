module

public import K3HermanRings.Reparam.Roots
import Mathlib.Tactic

/-! # One disk for each nonempty nearest-root region -/

public noncomputable section

namespace K3HermanRings.Reparam

open Metric Set Polynomial Filter K3HermanRings.Lattice
open scoped Topology

variable {P : Ax → ℂ[X]} {x a : ℂ} {d : ℕ} {r δ : ℝ}

theorem regular_cell (hd : ∀ i, (P i).natDegree ≤ d)
    {w : ℂ} (hw : w ∈ cell P x a r δ) (hw' : 0 < dist w a) (hm : IsMaxOn (fun z => dist z a)
      (cell P x a r δ) w) :
    ∃ D : Disk, cell P x a r δ ⊆ D.inner ∧
      ∀ z ∈ D.outer, z ∈ closedBall x (4*r) ∧ ∀ i, ‖(P i).eval z‖ ≤ 2*4^d*δ := by
  have hh : dist w a ≤ r := (hw.2.2 x (center_candidate _ _)).trans (mem_closedBall.mp hw.1)
  refine ⟨⟨a,dist w a,hw'⟩,fun _ hz => mem_closedBall.mpr (hm hz),?_⟩
  intro z hz
  have hza : dist z a ≤ 2 * dist w a := mem_closedBall.mp hz
  have hzw : dist z w ≤ 3 * dist w a := by
    linarith [dist_triangle z a w,dist_comm a w]
  refine ⟨mem_closedBall.mpr (by linarith [dist_triangle z w x,mem_closedBall.mp hw.1]),?_⟩
  intro i
  have he : ∀ b ∈ (P i).roots, dist z b ≤ 4 * dist w b := by
    intro b hb
    linarith [dist_triangle z w b,hw.2.2 b (root_candidate hb x)]
  exact (compare (P i) (hd i) he).trans
    ((mul_le_mul_of_nonneg_left (hw.2.1 i) (by positivity)).trans_eq (by ring))

theorem point_cell (hd' : 0 < d) (hr : 0 < r) (hδ : 0 < δ)
    {w : ℂ} (hw : w ∈ cell P x a r δ) (hw' : dist w a = 0) (hm : IsMaxOn (fun z => dist z a)
      (cell P x a r δ) w) :
    ∃ D : Disk, cell P x a r δ ⊆ D.inner ∧
      ∀ z ∈ D.outer, z ∈ closedBall x (4*r) ∧ ∀ i, ‖(P i).eval z‖ ≤ 2*4^d*δ := by
  have hu : ∀ᶠ z in 𝓝 w, ∀ i, ‖(P i).eval z‖ ≤ 2*4^d*δ := by
    refine eventually_all.mpr fun i => ?_
    have hp : 1 < (4:ℝ)^d := one_lt_pow₀ (by norm_num) hd'.ne'
    exact ((P i).continuous.norm.continuousAt.eventually (eventually_lt_nhds
      ((hw.2.1 i).trans_lt (by nlinarith)))).mono fun _ h => h.le
  obtain ⟨t,ht,ht'⟩ := nhds_basis_closedBall.mem_iff.mp hu
  refine ⟨⟨w,min t r/2,by positivity⟩,?_,?_⟩
  · intro z hz
    have he : dist z a ≤ dist w a := hm hz
    have hz' := dist_eq_zero.mp (le_antisymm (he.trans_eq hw') dist_nonneg)
    rw [hz',dist_eq_zero.mp hw']
    exact mem_closedBall_self (by dsimp; positivity)
  · intro z hz
    have he : dist z w ≤ 2 * (min t r / 2) := mem_closedBall.mp hz
    have hv : dist z w ≤ min t r := by linarith
    obtain ⟨hs,hl⟩ := le_min_iff.mp hv
    exact ⟨mem_closedBall.mpr (by linarith [dist_triangle z w x,mem_closedBall.mp hw.1]),
      ht' (mem_closedBall.mpr hs)⟩

theorem one_cell (hd : ∀ i, (P i).natDegree ≤ d) (hd' : 0 < d) (hr : 0 < r) (hδ : 0 < δ)
    (x a : ℂ) :
    ∃ S : Finset Disk, S.card ≤ 1 ∧
      (∀ z ∈ cell P x a r δ, ∃ D ∈ S, z ∈ D.inner) ∧
      ∀ D ∈ S, ∀ z ∈ D.outer, z ∈ closedBall x (4*r) ∧ ∀ i, ‖(P i).eval z‖ ≤ 2*4^d*δ := by
  rcases (cell P x a r δ).eq_empty_or_nonempty with he|hne
  · exact ⟨∅,by simp [he]⟩
  obtain ⟨w,hw,hm⟩ := (compact_cell P x a r δ).exists_isMaxOn hne
    (continuous_id.dist (continuous_const (y := a))).continuousOn
  obtain ⟨D,hD,hD'⟩ := (dist_nonneg (x := w) (y := a)).eq_or_lt.elim
    (fun h => point_cell (P := P) hd' hr hδ hw h.symm hm) (fun h => regular_cell hd hw h hm)
  exact ⟨{D},by simpa [Set.subset_def] using And.intro hD hD'⟩

theorem polynomial_disks (hd : ∀ i, (P i).natDegree ≤ d) (hd' : 0 < d) (hr : 0 < r) (hδ : 0 < δ)
    (x : ℂ) :
    ∃ S : Finset Disk, S.card ≤ 4*d + 1 ∧
      (∀ z ∈ closedBall x r, (∀ i, ‖(P i).eval z‖ ≤ 2*δ) → ∃ D ∈ S, z ∈ D.inner) ∧
      ∀ D ∈ S, ∀ z ∈ D.outer, z ∈ closedBall x (4*r) ∧ ∀ i, ‖(P i).eval z‖ ≤ 2*4^d*δ := by
  classical
  choose S hs hh hl using one_cell hd hd' hr hδ x
  refine ⟨(candidates P x).biUnion S,?_,?_,?_⟩
  · simpa using (Finset.card_biUnion_le_card_mul (candidates P x) S 1 (fun a _ => hs a)).trans
      (Nat.mul_le_mul_right 1 (count_candidates hd x))
  · intro z hz hp
    obtain ⟨a,ha,hza⟩ := assigned hz hp
    obtain ⟨D,hD,hzD⟩ := hh a z hza
    exact ⟨D,Finset.mem_biUnion.mpr ⟨a,ha,hD⟩,hzD⟩
  · intro D hD
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hD
    exact hl a D ha

end K3HermanRings.Reparam
end
