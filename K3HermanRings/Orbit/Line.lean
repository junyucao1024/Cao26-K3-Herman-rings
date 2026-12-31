module

public import K3HermanRings.Lattice.Graph
public import K3HermanRings.Monotonicity.Estimate
import Mathlib.Tactic

/-! # Uniform affine coordinates on the projective line -/

@[expose] public noncomputable section

namespace K3HermanRings.Orbit

open Projective Intersection Metric Set Filter Model
open scoped Topology

def vec (i : Digit) (z : ℂ) : Vec := basis i + z • basis (i+1)

theorem vec_main (i : Digit) (z : ℂ) : vec i z i = 1 := by
  fin_cases i <;> norm_num [vec]

theorem vec_aux (i : Digit) (z : ℂ) : vec i z (i+1) = z := by
  fin_cases i <;> norm_num [vec]

theorem vec_ne (i : Digit) (z : ℂ) : vec i z ≠ 0 := rep_ne (i := i) (by rw [vec_main]; exact one_ne_zero)

def line (i : Digit) (z : ℂ) := point (vec i z)

theorem line_cont (i : Digit) : Continuous (line i) :=
  continuous_iff_continuousAt.mpr fun z =>
    (point_cont (vec_ne i z)).comp (f := vec i) (by unfold vec; fun_prop)

theorem line_rep (i : Digit) (z : ℂ) : (line i z).rep i ≠ 0 :=
  (digit_iff (vec_ne i z) rfl).mpr (by rw [vec_main]; exact one_ne_zero)

theorem affine_line (i : Digit) (z : ℂ) : affine i (line i z) = z := by
  rw [line,affine_eq (vec_ne i z) rfl,vec_main,vec_aux,div_one]

theorem line_affine {i : Digit} {p : PLine} (h : p.rep i ≠ 0) :
    line i (affine i p) = p :=
  affine_inj (line_rep _ _) h (affine_line _ _)

def box (i : Digit) (R : ℝ) := line i '' closedBall 0 R

theorem compact_box (i : Digit) (R : ℝ) : IsCompact (box i R) :=
  (isCompact_closedBall _ _).image (line_cont _)

theorem box_iff {p : PLine} {i : Digit} {R : ℝ} :
    p ∈ box i R ↔ p.rep i ≠ 0 ∧ ‖affine i p‖ ≤ R := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨line_rep _ _,by rw [affine_line]; simpa using hz⟩
  · exact fun h => ⟨affine i p,by simpa using h.2,line_affine h.1⟩

theorem pick (p : PLine) : ∃ i, p ∈ box i 1 := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖p.rep i‖)
    Finset.univ_nonempty
  obtain ⟨l,hl⟩ := good_digit p
  have hp := (norm_pos_iff.mpr hl).trans_le (hi l (Finset.mem_univ _))
  refine ⟨i,box_iff.mpr ⟨norm_pos_iff.mp hp,?_⟩⟩
  rw [affine,norm_div,div_le_iff₀ hp,one_mul]
  exact hi _ (Finset.mem_univ _)

theorem both {P : Digit → ℝ → Prop}
    (hm : ∀ i r t, 0 < t → t ≤ r → P i r → P i t)
    (h : ∀ i, ∃ r > 0, P i r) : ∃ r > 0, ∀ i, P i r := by
  obtain ⟨a,ha,ha'⟩ := h 0
  obtain ⟨b,hb,hb'⟩ := h 1
  have hr := lt_min ha hb
  refine ⟨_,hr,fun i => ?_⟩
  fin_cases i
  · exact hm 0 a _ hr (min_le_left _ _) ha'
  · exact hm 1 b _ hr (min_le_right _ _) hb'

theorem from_affine {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ (i : Digit) (p q : PLine), p ∈ box i 1 → q.rep i ≠ 0 →
      ‖affine i q - affine i p‖ ≤ δ → dist q p < ε := by
  apply both
  · intro i r t _ hle h p q hp hq hdis
    exact h _ _ hp hq (hdis.trans hle)
  intro i
  obtain ⟨δ,hδ,hd⟩ := uniformContinuousOn_iff.mp
    ((isCompact_closedBall 0 2).uniformContinuousOn_of_continuous (line_cont i).continuousOn) ε he
  refine ⟨min 1 (δ/2),by positivity,?_⟩
  intro p q hp hq hx
  obtain ⟨hp',hl⟩ := box_iff.mp hp
  have h₁ : ‖affine i q‖ ≤ 2 := by
    linarith [norm_le_norm_sub_add (affine i q) (affine i p),hx.trans (min_le_left _ _)]
  have h₂ : ‖affine i p‖ ≤ 2 := by linarith
  have hh := hd (affine i q) (by simpa using h₁) (affine i p) (by simpa using h₂)
    (by rw [dist_eq_norm]; linarith [hx.trans (min_le_right _ _)])
  rwa [line_affine hq,line_affine hp'] at hh

theorem to_affine {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ (i : Digit) (p q : PLine), p ∈ box i 1 → dist q p < δ →
      q.rep i ≠ 0 ∧ ‖affine i q - affine i p‖ < ε := by
  apply both
  · intro i r t _ hle h p q hp hdis
    exact h _ _ hp (hdis.trans_le hle)
  intro i
  obtain ⟨u,hu,hu'⟩ := (compact_box i 1).exists_thickening_subset_open
    (t := {q : PLine | q.rep i ≠ 0})
    (isOpen_iff_mem_nhds.mpr fun _ h => nonvanishing h) (fun _ h => (box_iff.mp h).1)
  have hv := (compact_box i 1).uniformContinuousAt_of_continuousAt (affine i)
    (fun _ hp => affine_cont (box_iff.mp hp).1) (dist_mem_uniformity he)
  obtain ⟨v,hv,hv'⟩ := mem_uniformity_dist.mp hv
  refine ⟨min u v,lt_min hu hv,?_⟩
  intro p q hp hdis
  have hq : q.rep i ≠ 0 := hu' (mem_thickening_iff.mpr ⟨p,hp,hdis.trans_le (min_le_left _ _)⟩)
  have hh : dist (affine i p) (affine i q) < ε :=
    hv' (a := p) (b := q) (by rw [dist_comm]; exact hdis.trans_le (min_le_right _ _)) hp
  rw [dist_comm,dist_eq_norm] at hh
  exact ⟨hq,hh⟩

end K3HermanRings.Orbit
end
