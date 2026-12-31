module

public import K3HermanRings.Wedge.Compare
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic

/-! # Unrestricted joint weak convergence of the mixed products -/

@[expose] public noncomputable section

namespace K3HermanRings.Wedge

open Projective Geometry Model Penteract Deck Intersection Pencil Set Filter MeasureTheory
  K3HermanRings.Lattice Volume Green K3HermanRings.Maximal
open scoped Topology Real ContDiff

variable {s : Param}

variable (h : Good s) (A : C(Surface s,ℝ)) (d : Bool)

theorem smooth_cauchy (ha : Smooth A) :
    CauchySeq (fun j : ℕ × ℕ => pair h d j.1 j.2 A) := by
  refine Metric.cauchySeq_iff.2 fun ε hε => ?_
  obtain ⟨N,hN⟩ := tail h d A ha (half_pos hε)
  obtain ⟨M,hM⟩ := tail h (!d) A ha (half_pos hε)
  refine ⟨(N,M),fun j hj k hk => ?_⟩
  rw [Real.dist_eq]
  refine (abs_sub_le _ (pair h d k.1 j.2 A) _).trans_lt (lt_of_lt_of_eq
    (add_lt_add (hN j.1 hj.1 k.1 hk.1 j.2) ?_) (add_halves ε))
  rw [switch h d k.1 j.2,switch h d k.1 k.2]
  exact hM j.2 hj.2 k.2 hk.2 _

def smoothAlgebra (s : Param) : Subalgebra ℝ C(Surface s,ℝ) where
  carrier := {A | Smooth A}
  add_mem' := fun h₁ h₂ => Smooth.add h₁ h₂
  mul_mem' := fun h₁ h₂ => Smooth.mul h₁ h₂
  zero_mem' := Smooth.const 0
  one_mem' := Smooth.const 1
  algebraMap_mem' := fun c => Smooth.const c

include h in
theorem separates : (smoothAlgebra s).SeparatesPoints := by
  intro p q hpq
  obtain ⟨U,j,x,hx,hj,rfl⟩ := atlas h p
  have hw : j ⁻¹' {q}ᶜ ∈ 𝓝 x :=
    (hj.analytic _ hx).cont.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hpq)
  obtain ⟨K,L,χ,_,hs,hn,hχ,h₁,h₀⟩ := cutoff hj hx hw
  refine ⟨χ,⟨⟨χ,hχ.cont h⟩,hχ,rfl⟩,?_⟩
  have hq : q ∉ j '' K := fun ⟨y,hy,he⟩ => (hs hy).2 he
  rw [h₁ _ (mem_of_mem_nhds hn),h₀ _ hq]
  exact one_ne_zero

theorem subtract (B : C(Surface s,ℝ)) (n m) :
    dist (pair h d n m B) (pair h d n m A) ≤ ‖B-A‖ * (24*π^2) := by
  have hi (B : C(Surface s,ℝ)) :
      Integrable (fun p => B p * density h d n m p) (area h) :=
    integrable h (B.continuous.mul (continuous h d n m))
  rw [Real.dist_eq,pair,pair,← integral_sub (hi B) (hi A)]
  simp only [← sub_mul]
  exact pair_bound h d n m (B-A)

theorem joint : ∃ L, Tendsto (fun j : ℕ × ℕ => pair h d j.1 j.2 A) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.2 fun ε hε => ?_
  obtain ⟨B,hB⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    (smoothAlgebra s) (separates h) A (ε / 3 / (24*π^2)) (by positivity)
  have hb := (lt_div_iff₀ (by positivity : 0 < 24 * π^2)).mp hB
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.1 (smooth_cauchy h B d B.2) (ε/3) (by positivity)
  refine ⟨N,fun j hj k hk => ?_⟩
  have hj' := (subtract h A d B j.1 j.2).trans_lt hb
  rw [dist_comm] at hj'
  have hk' := (subtract h A d B k.1 k.2).trans_lt hb
  refine (dist_triangle _ (pair h d j.1 j.2 B) _).trans_lt ?_
  refine (add_lt_add_of_lt_of_le hj' (dist_triangle _ (pair h d k.1 k.2 B) _)).trans ?_
  linarith [hN j hj k hk]

end K3HermanRings.Wedge
end
