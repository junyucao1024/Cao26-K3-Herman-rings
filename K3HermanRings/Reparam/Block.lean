module

public import K3HermanRings.Reparam.Disk
public import K3HermanRings.Orbit.Lipschitz
import Mathlib.Tactic

/-! # One block on a normalized complex line -/

@[expose] public noncomputable section

namespace K3HermanRings.Reparam

open Metric Set Filter K3HermanRings.Lattice Orbit Projective Penteract Deck Intersection
open scoped Topology

variable {s : Param} {L δ ε : ℝ} {d m : ℕ} {F : Surface s → Surface s}
  {p : Surface s} {c : ℂ → Surface s}

structure Block (F : Surface s → Surface s) (L : ℝ) (d m : ℕ) (δ ε : ℝ) : Prop where
  bound : Orbit.Bound F L
  degree : 0 < d
  scale : 0 < δ
  size : L^(d*m) * (allowance d * δ) ≤ L⁻¹
  pos : 0 < ε
  adapt : ∀ p q : Surface s, dist q p < ε → near p q δ

theorem block (h : Orbit.Bound F L) (hd : 0 < d) (m : ℕ) : ∃ δ ε, Block F L d m δ ε := by
  have hl := h.large
  have ha := allowance_pos d
  let δ := L⁻¹ / (L^(d*m) * allowance d)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨ε,he,he'⟩ := close_of_dist hδ
  refine ⟨δ,ε,h,hd,hδ,?_,he,fun p _ => he' (selected p)⟩
  unfold δ
  rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)]

def Curve (F : Surface s → Surface s) (c : ℂ → Surface s) :=
  ∀ n : ℕ, ∀ z ∈ unit.outer, ∀ b : Choice, Fit b (F^[n] (c z)) → ∀ i,
    AnalyticAt ℂ (fun w => read b (F^[n] (c w)) i) z

def Controlled (F : Surface s → Surface s) (c : ℂ → Surface s) (p : Surface s)
    (A : ℝ) (n : ℕ) (D : Disk) :=
  D.outer ⊆ unit.outer ∧ ∀ z ∈ D.outer, near (F^[n] p) (F^[n] (c z)) A

theorem Block.image (h : Block F L d m δ ε) {n : ℕ} {D : Disk}
    (hD : Controlled F c p (allowance d * δ) n D) (z) (hz : z ∈ D.outer) :
    near (F^[d*m+n] p) (F^[d*m+n] (c z)) (allowance d * L^(d*m) * δ) := by
  have hδ := h.scale
  have ha := allowance_pos d
  rw [Function.iterate_add_apply,Function.iterate_add_apply,mul_comm (allowance d),mul_assoc]
  exact h.bound.iterate _ (by positivity) h.size (hD.2 z hz)

theorem Block.refine_disk (h : Block F L d m δ ε) (hc : Curve F c)
    {n : ℕ} {D : Disk} (hD : Controlled F c p (allowance d * δ) n D) :
    ∃ S : Finset Disk, (S.card : ℝ) ≤ cost d m L ∧
      (∀ z ∈ D.inner, dist (F^[d*m+n] (c z)) (F^[d*m+n] p) < ε → ∃ E ∈ S, z ∈ E.inner) ∧
      ∀ E ∈ S, Controlled F c p (allowance d * δ) (d*m+n) E := by
  classical
  let k := d*m+n
  let q := F^[k] p
  let b := select q
  let G (z : ℂ) := F^[k] (c (D.map z))
  let f (i : Ax) (z : ℂ) := read b (G z) i - read b q i
  have he (z) (hz : z ∈ unit.outer) :
      Close b q (G z) (allowance d * L^(d*m) * δ) :=
    h.image hD _ (D.outer_map hz)
  have hf (i) : AnalyticOnNhd ℂ (f i) unit.outer := by
    intro z hz
    exact ((hc k _ (hD.1 (D.outer_map hz)) b (he z hz).1 i).comp (D.analytic z)).sub
      analyticAt_const
  obtain ⟨S,hs,hz,hg⟩ := step (m := m) h.bound.large h.degree h.scale hf
    (fun i z hzo => (he z hzo).le i)
  refine ⟨S.image D.sub,le_trans (Nat.cast_le.mpr Finset.card_image_le) hs,?_,?_⟩
  · intro z hzi hdis
    obtain ⟨u,hu,rfl⟩ := D.inner_rep hzi
    obtain ⟨E,hE,huE⟩ := hz _ hu fun i => (h.adapt _ _ hdis).le i
    exact ⟨_,Finset.mem_image_of_mem D.sub hE,by rw [← Disk.map_inner]; exact mem_image_of_mem _ huE⟩
  · intro D' hD'
    obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hD'
    have ha := allowance_pos d
    have hb := h.scale
    constructor
    · rw [← Disk.map_outer]
      rintro _ ⟨z,hzo,rfl⟩
      exact hD.1 (D.outer_map (hg E hE z hzo).1)
    · rw [← Disk.map_outer]
      rintro _ ⟨z,hzo,rfl⟩
      have hv := hg E hE z hzo
      exact (close_iff (by positivity)).mpr ⟨(he z hv.1).1,hv.2⟩

end K3HermanRings.Reparam
end
