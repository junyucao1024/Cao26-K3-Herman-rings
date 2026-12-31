module

public import K3HermanRings.Reparam.Taylor
public import K3HermanRings.Reparam.Net
import Mathlib.Tactic

/-!
# A one-dimensional holomorphic reparametrization lemma

The four components are handled at once. For a block of length
d m the cost has the form C(d) L^(2m).
-/

@[expose] public noncomputable section

namespace K3HermanRings.Reparam

open Metric Set Polynomial Filter K3HermanRings.Lattice
open scoped Topology

variable {L δ : ℝ} {d m : ℕ} {f : Ax → ℂ → ℂ}

def fixed (d : ℕ) := 16 * (factor d)^2 * (4*(d:ℝ)+1)

def cost (d m : ℕ) (L : ℝ) := fixed d * L^(2*m)

theorem fixed_pos (d : ℕ) : 0 < fixed d := by
  have hh := factor_lb d
  unfold fixed
  positivity

theorem cost_pos (hL : 1 ≤ L) (d m : ℕ) : 0 < cost d m L :=
  mul_pos (fixed_pos _) (pow_pos (by linarith) _)

theorem mesh_sub (hL : 1 ≤ L) (d m : ℕ) {x : ℂ} (hx : x ∈ unit.inner) :
    closedBall x (4 * mesh d m L) ⊆ unit.outer := by
  intro z hz
  change dist x (0:ℂ) ≤ 1 at hx
  change dist z (0:ℂ) ≤ 2 * 1
  linarith [dist_triangle z x 0,mem_closedBall.mp hz,mesh_small hL d m]

theorem local_step (hL : 1 ≤ L) (hd : 0 < d) (hδ : 0 < δ)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) unit.outer)
    (hb : ∀ i, ∀ z ∈ unit.outer, ‖f i z‖ ≤ allowance d * L^(d*m) * δ)
    {x : ℂ} (hx : x ∈ unit.inner) :
    ∃ S : Finset Disk, S.card ≤ 4*d + 1 ∧
      (∀ z ∈ closedBall x (mesh d m L), (∀ i, ‖f i z‖ ≤ δ) → ∃ D ∈ S, z ∈ D.inner) ∧
      ∀ D ∈ S, ∀ z ∈ D.outer, z ∈ unit.outer ∧ ∀ i, ‖f i z‖ ≤ allowance d * δ := by
  choose P hP he using fun i => one_polynomial hL hd hδ (hf i) (hb i) hx
  obtain ⟨S,hs,hg,hh⟩ := polynomial_disks hP hd (mesh_pos hL d m) hδ x
  refine ⟨S,hs,?_,?_⟩
  · intro z hz hz'
    apply hg z hz
    intro i
    have ht := he i z (closedBall_subset_closedBall (by linarith [mesh_pos hL d m]) hz)
    linarith [norm_le_norm_sub_add ((P i).eval z) (f i z),norm_sub_rev (f i z) ((P i).eval z),hz' i]
  · intro D hD z hz
    obtain ⟨hz',hp⟩ := hh D hD z hz
    refine ⟨mesh_sub hL d m hx hz',fun i => ?_⟩
    unfold allowance
    linarith [norm_le_norm_sub_add (f i z) ((P i).eval z),hp i,he i z hz']

theorem step (hL : 1 ≤ L) (hd : 0 < d) (hδ : 0 < δ)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) unit.outer)
    (hb : ∀ i, ∀ z ∈ unit.outer, ‖f i z‖ ≤ allowance d * L^(d*m) * δ) :
    ∃ S : Finset Disk, (S.card:ℝ) ≤ cost d m L ∧
      (∀ z ∈ unit.inner, (∀ i, ‖f i z‖ ≤ δ) → ∃ D ∈ S, z ∈ D.inner) ∧
      ∀ D ∈ S, ∀ z ∈ D.outer, z ∈ unit.outer ∧ ∀ i, ‖f i z‖ ≤ allowance d * δ := by
  classical
  have hsmall : mesh d m L ≤ 1 := by linarith [mesh_small hL d m]
  obtain ⟨A,ha,ha',he⟩ := plane_net (mesh_pos hL d m) hsmall
  choose! S hs hh hl using fun x (hx : x ∈ A) => local_step hL hd hδ hf hb (ha hx)
  refine ⟨A.biUnion S,?_,?_,?_⟩
  · have hu : ((A.biUnion S).card:ℝ) ≤ A.card * (4*(d:ℝ)+1) := by
      exact_mod_cast Finset.card_biUnion_le_card_mul A S _ hs
    apply hu.trans
    have hm := mesh_pos hL d m
    apply le_of_mul_le_mul_right _ (pow_pos hm 2)
    apply le_trans (b := 16 * (4*(d:ℝ)+1))
    · rw [mul_right_comm]
      gcongr
    have h := factor_lb d
    unfold cost fixed mesh
    rw [mul_comm 2 m,pow_mul]
    exact le_of_eq (by field_simp)
  · intro z hz hz'
    obtain ⟨x,hx,hxz⟩ := he z hz
    obtain ⟨D,hD,hzD⟩ := hh x hx z hxz hz'
    exact ⟨D,Finset.mem_biUnion.mpr ⟨x,hx,hD⟩,hzD⟩
  · intro D hD
    obtain ⟨x,hx,hD'⟩ := Finset.mem_biUnion.mp hD
    exact hl x hx D hD'

end K3HermanRings.Reparam
end
