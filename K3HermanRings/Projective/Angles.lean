module

public import K3HermanRings.Projective.Ratio
public import K3HermanRings.Model.Entire
public import K3HermanRings.Projective.Surface
import Mathlib.Tactic

/-! # The two-coordinate angular charts -/

@[expose] public noncomputable section

namespace K3HermanRings.Projective

open Filter Model
open scoped Topology

def lines (z : CPhase) : VPair := fun i => cayley (z i)
def dirs (z : CPhase) : PPair := proj (lines z)
def ratios (p : PPair) : CPhase := fun i => ratio (p i)

theorem lines_valid (z : CPhase) : Valid (lines z) := fun _ => cayley_ne _

@[fun_prop] theorem lines_diff : Differentiable ℂ lines := by
  exact differentiable_pi.mpr fun i => differentiable_pi.mpr fun j =>
    (cayley_entry j).comp (differentiable_apply i)

@[fun_prop] theorem dirs_cont : Continuous dirs :=
  continuous_iff_continuousAt.mpr fun z => (proj_cont (lines_valid z)).comp
    (f := lines) lines_diff.continuous.continuousAt

@[simp] theorem ratios_dirs (z : CPhase) : ratios (dirs z) = wind z :=
  funext fun _ => ratio_direction _

theorem dirs_eq (z w : CPhase) : dirs z = dirs w ↔ wind z = wind w := by
  rw [funext_iff,funext_iff (f := wind z)]
  exact forall_congr' fun _ => direction_eq _ _

@[simp] theorem dirs_turn (z : CPhase) (k : Mode) : dirs (z + turn k) = dirs z :=
  (dirs_eq _ _).mpr (wind_turn z k)

theorem dirs_locus (s : Param) (x y : CPhase) :
    (dirs x,dirs y) ∈ locus s ↔ angles s x y = 0 :=
  locus_iff s (lines_valid _) (lines_valid _)

@[simp] theorem dirs_star (z : CPhase) : conjPair (dirs z) = dirs (star z) :=
  funext fun _ => conjugate_direction _

theorem ratios_cont {p : PPair} (hp : Nonvanishing (ratios p)) : ContinuousAt ratios p :=
  continuousAt_pi.mpr fun i => (ratio_cont (hp i)).comp
    (f := fun q : PPair => q i) (continuous_apply i).continuousAt

theorem ratios_inj {p q : PPair} (hp : Nonvanishing (ratios p)) (he : ratios p = ratios q) :
    p = q := funext fun i => ratio_inj (hp i) (congrFun he i)

theorem dirs_real (p : PPair) : conjPair p = p ↔ ∃ x : Phase, dirs (cpx x) = p := by
  constructor
  · intro h
    have hr : ratios p ∈ core := fun i => real_ratio (congrFun h i)
    rw [← core_image] at hr
    obtain ⟨x,hx⟩ := hr
    refine ⟨x,ratios_inj ?_ ?_⟩
    · rw [ratios_dirs]; exact wind_nonvanishing _
    · rw [ratios_dirs]; exact hx
  · rintro ⟨x,rfl⟩
    rw [dirs_star,star_cpx]

def arc (z : CPhase) := localLog z ∘ ratios

@[simp] theorem arc_self (z : CPhase) : arc z (dirs z) = z := by simp [arc]

theorem arc_cont (z : CPhase) : ContinuousAt (arc z) (dirs z) :=
  (localLog_diff z).continuousAt.comp_of_eq (ratios_cont
    (show Nonvanishing (ratios (dirs z)) by rw [ratios_dirs]; exact wind_nonvanishing _))
    (ratios_dirs _)

theorem dirs_arc (z : CPhase) : ∀ᶠ p in 𝓝 (dirs z), dirs (arc z p) = p := by
  have hn : Nonvanishing (ratios (dirs z)) := by rw [ratios_dirs]; exact wind_nonvanishing _
  filter_upwards [(ratios_cont hn).tendsto.eventually (nonvanishing_nhds hn)] with p hp
  symm
  exact ratios_inj hp (by rw [ratios_dirs]; exact (wind_localLog z hp).symm)

theorem dirs_open_at (z : CPhase) : map dirs (𝓝 z) = 𝓝 (dirs z) := by
  refine le_antisymm (dirs_cont.tendsto _) (le_map_of_right_inverse (mba := arc z)
    (dirs_arc z) ?_)
  simpa only [arc_self] using (arc_cont z).tendsto

theorem ratios_proj_diff {x : VPair} (hx : Valid x) (hn : Nonvanishing (ratios (proj x))) :
    DifferentiableAt ℂ (ratios ∘ proj) x := by
  apply differentiableAt_pi.mpr
  intro i
  have he : (fun y => (ratios ∘ proj) y i) =ᶠ[𝓝 x] (fun y : VPair => quotient (y i)) := by
    filter_upwards [hx.eventually] with y hy
    exact ratio_point (hy i)
  have hm : quotient (x i) ≠ 0 := by rw [← ratio_point (hx i)]; exact hn i
  exact ((quotient_diff hm).comp x (f := fun y : VPair => y i)
    (differentiable_apply _ _)).congr_of_eventuallyEq he

theorem arc_proj_diff {x : VPair} {z : CPhase} (hx : Valid x) (he : proj x = dirs z) :
    DifferentiableAt ℂ (arc z ∘ proj) x := by
  have hn : ratios (proj x) = wind z := by rw [he,ratios_dirs]
  have h := ratios_proj_diff hx (by rw [hn]; exact wind_nonvanishing _)
  have hd : DifferentiableAt ℂ (localLog z) ((ratios ∘ proj) x) := by
    rw [Function.comp_apply,hn]; exact localLog_diff z
  exact hd.comp x h

end K3HermanRings.Projective
end
