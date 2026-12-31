module

public import K3HermanRings.Green.Positive
import Mathlib.Tactic

/-! # One bound for all the pencil pairings of a fixed test potential -/

@[expose] public noncomputable section

namespace K3HermanRings.Green

open Projective Geometry Model Penteract Deck Intersection Pencil Set Filter Calculus MeasureTheory
  K3HermanRings.Lattice Residue Volume Picard
open scoped Topology Real ContDiff

variable {s : Param}

open Metric

variable (h : Good s) {U K : Set CPhase} {j : CPhase → Surface s}
  {F : Surface s → ℝ}

theorem dominated_chart (hF : Smooth F) (hj : Chart U j) (hk : IsCompact K) (hs : K ⊆ U) :
    ∃ C : ℝ, ∀ x ∈ K, ∀ v, |lap (F ∘ j) x v| ≤ C * densityAt h 0 j v x := by
  let u (z : CPhase × CPhase) := lap (F ∘ j) z.1 z.2 / densityAt h 0 j z.2 z.1
  have hu : ContinuousOn u (K ×ˢ sphere 0 1) := by
    rintro ⟨x,v⟩ ⟨hx,hv⟩
    have hn : v ≠ 0 := by rintro rfl; simp at hv
    exact ((joint_lap (hF hj (hs hx)) v).div (joint_density h hj (hs hx) v)
      (definite h hj (hs hx) hn).ne').continuousWithinAt
  obtain ⟨C,hc⟩ := (hk.prod (isCompact_sphere _ _)).exists_bound_of_continuousOn hu
  refine ⟨C,fun x hx v => ?_⟩
  by_cases hv : v = 0
  · subst v
    simpa using (show |lap (F ∘ j) x ((0:ℂ) • (0:CPhase))| ≤
        C * densityAt h 0 j ((0:ℂ) • (0:CPhase)) x from by
      rw [lap_scale,scale_density h hj (hs hx)]; simp)
  let c : ℂ := (‖v‖ : ℂ)⁻¹
  have hn : c ≠ 0 := inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr hv)
  have hm : c • v ∈ sphere 0 1 := by
    simp [c,norm_smul,norm_ne_zero_iff.mpr hv]
  have he := hc (x,c • v) ⟨hx,hm⟩
  change ‖lap (F ∘ j) x (c • v) / densityAt h 0 j (c • v) x‖ ≤ C at he
  have hp := definite h hj (hs hx) (smul_ne_zero hn hv)
  rw [norm_div,Real.norm_of_nonneg hp.le,div_le_iff₀ hp,Real.norm_eq_abs,
    lap_scale,abs_mul,abs_of_nonneg (sq_nonneg _),scale_density h hj (hs hx),mul_left_comm C] at he
  exact le_of_mul_le_mul_left he (pow_pos (norm_pos_iff.mpr hn) 2)

def trace (h : Good s) (P : Pencil s) (p : Surface s) := ∑ a, Pencil.mixed h (H s a) P p

theorem trace_nonneg (P : Pencil s) (p : Surface s) : 0 ≤ trace h P p :=
  Finset.sum_nonneg fun _ _ => mixed_nonneg _ _ _ _

theorem trace_chart (P : Pencil s) (hj : Chart U j) {x} (hx : x ∈ U) (i : Digit)
    (hi : (P (j x)).rep i ≠ 0) :
    ‖Residue.omega j x‖^2 * trace h P (j x) =
      density (P.localFun j i x) * densityAt h 0 j (ham (P.localFun j i) x) x := by
  simp only [trace,densityAt,shift_zero,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Form.product h _ P hj hx hi

theorem dominated (hF : Smooth F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Surface s) P, |Form.coeff h (ddc hF) P p| ≤ C * trace h P p := by
  let ok := fun (C : ℝ) p => ∀ P, |Form.coeff h (ddc hF) P p| ≤ C * trace h P p
  have mono {C D : ℝ} {p} (hcd : C ≤ D) (hc : ok C p) : ok D p :=
    fun P => (hc P).trans (mul_le_mul_of_nonneg_right hcd (trace_nonneg h P p))
  suffices ∃ C, 0 ≤ C ∧ ∀ p ∈ (univ : Set (Surface s)), ok C p by simpa [ok] using this
  refine isCompact_univ.induction_on (p := fun V => ∃ C, 0 ≤ C ∧ ∀ p ∈ V, ok C p) ?_ ?_ ?_ ?_
  · exact ⟨0,le_rfl,by simp⟩
  · rintro V W hv ⟨C,hc,he⟩
    exact ⟨C,hc,fun y hy => he y (hv hy)⟩
  · rintro V W ⟨C,hc,he⟩ ⟨D,_,he'⟩
    exact ⟨max C D,hc.trans (le_max_left _ _),fun y hy => hy.elim
      (fun h => mono (le_max_left _ _) (he y h))
      (fun h => mono (le_max_right _ _) (he' y h))⟩
  intro p _
  obtain ⟨V,g,y,hy,hg,rfl⟩ := atlas h p
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (hg.domain.mem_nhds hy)
  obtain ⟨C,hC⟩ := dominated_chart h hF hg (isCompact_closedBall _ _) hs
  refine ⟨g '' closedBall y r,?_,max C 0,le_max_right _ _,?_⟩
  · apply mem_nhdsWithin_of_mem_nhds
    rw [← hg.map_nhds hy]
    exact image_mem_map (closedBall_mem_nhds _ hr)
  rintro _ ⟨x,hx,rfl⟩
  apply mono (le_max_left _ _)
  intro P
  have hp := sq_pos h hg (hs hx)
  have hi := digit_ne (P (g x))
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,Form.product h _ P hg (hs hx) hi,abs_mul,
    abs_of_pos (density_pos _),abs_of_pos hp,mul_left_comm,trace_chart h P hg (hs hx) _ hi,
    mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hC x hx _) (density_pos _).le

end K3HermanRings.Green
end
