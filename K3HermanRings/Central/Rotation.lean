module

public import K3HermanRings.Dynamics.Tori
import Mathlib.Tactic

/-! # Coordinatewise real projectivities in the central fiber -/

@[expose] public noncomputable section

namespace K3HermanRings.Central

open Projective Model Penteract Graph Set Filter Metric
open scoped Topology Real



/-- Homogeneous degree-one maps with real coefficients on each factor. -/
def move (t : ℝ) (v : Vec) : Vec :=
  ![v 0 - (t:ℂ) * v 1, v 1 + (t:ℂ) * v 0]

def lift (t : Phase) (v : VPair) : VPair := fun i => move (t i) (v i)

def rotate (t : Phase) (p : PPair) := proj (lift t (rep p))

variable (t : Phase) {p : PPair}

theorem move_cancel (a : ℝ) (x : Vec) :
    move (-a) (move a x) = (1+(a:ℂ)^2) • x := by
  funext i
  fin_cases i <;> simp [move] <;> ring

theorem factor_ne (a : ℝ) : 1+(a:ℂ)^2 ≠ 0 := by
  exact_mod_cast (by positivity : (1:ℝ) + a^2 ≠ 0)

theorem move_ne (a : ℝ) {x : Vec} (hx : x ≠ 0) : move a x ≠ 0 := by
  intro he
  apply (smul_ne_zero (factor_ne a) hx)
  rw [← move_cancel,he]
  funext i
  fin_cases i <;> simp [move]

theorem move_smul (a : ℝ) (b : ℂ) (x : Vec) : move a (b • x) = b • move a x := by
  funext i
  fin_cases i <;> simp [move] <;> ring

theorem lift_valid {v : VPair} (hv : Valid v) : Valid (lift t v) :=
  fun i => move_ne _ (hv i)

theorem rotate_proj {v : VPair} (hv : Valid v) : rotate t (proj v) = proj (lift t v) := by
  obtain ⟨b,hb,he⟩ := scale_rep hv rfl
  rw [rotate,he]
  funext i
  simp only [proj,lift,move_smul,point_smul (hb i) (move_ne _ (hv i))]

theorem rotate_cancel (p : PPair) : rotate (-t) (rotate t p) = p := by
  change rotate (-t) (proj (lift t (rep p))) = p
  rw [rotate_proj _ (lift_valid t (valid_rep p))]
  funext i
  simp only [proj,lift,Pi.neg_apply,move_cancel,rep,point_smul (factor_ne _) (p i).rep_ne_zero,
    point_rep]

@[simp] theorem rotate_zero (p : PPair) : rotate 0 p = p := by
  have he : lift 0 (rep p) = rep p := by
    funext i j
    fin_cases j <;> simp [lift,move]
  rw [rotate,he,proj_rep]

@[fun_prop] theorem lift_cont : Continuous (fun p : Phase × VPair => lift p.1 p.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases j <;> simp [lift,move] <;> fun_prop

@[fun_prop] theorem rotate_cont : Continuous (fun p : Phase × PPair => rotate p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨a,p⟩
  obtain ⟨u,hc,he⟩ := local_lift p
  have hn : ContinuousAt (fun z : Phase × PPair => lift z.1 (u z.2)) (a,p) :=
    lift_cont.continuousAt.comp (continuousAt_fst.prodMk_nhds (hc.comp continuousAt_snd))
  refine ((proj_cont (lift_valid a he.self_of_nhds.1)).comp
    (f := fun z : Phase × PPair => lift z.1 (u z.2)) hn).congr ?_
  filter_upwards [continuousAt_snd.tendsto.eventually he] with z hz
  exact (rotate_proj z.1 hz.1).symm.trans (congrArg (rotate z.1) hz.2)

theorem relation (a : ℝ) (x y : Vec) :
    det x (move a y) = -bilinear (a:ℂ) x y := by simp [det,move,bilinear]; ring

theorem rotate_dirs (z : CPhase) : rotate t (dirs z) = dirs (z + cpx (frequency t)) := by
  rw [dirs,rotate_proj _ (lines_valid z),dirs,eq_comm,
    proj_eq (lines_valid _) (lift_valid _ (lines_valid _))]
  intro i
  rw [lift,relation,neg_eq_zero]
  have hn : cs (frequency t i) ≠ 0 := by
    rw [frequency,cs_real,show π * (Real.arctan (t i) / π) = Real.arctan (t i) by field_simp]
    exact_mod_cast (Real.cos_arctan_pos _).ne'
  apply mul_left_cancel₀ hn
  have he := scaled_bilinear hn ((z + cpx (frequency t)) i) (z i)
  rw [show Real.tan (π * frequency t i) = t i from congrFun (tune_frequency _) i] at he
  rw [mul_zero]
  exact he.trans (by simp [cpx,add_sub_cancel_left])

theorem rotate_real (hp : conjPair p = p) : conjPair (rotate t p) = rotate t p := by
  obtain ⟨x,rfl⟩ := (dirs_real _).mp hp
  rw [rotate_dirs,← cpx_add]
  exact (dirs_real _).mpr ⟨_,rfl⟩

end K3HermanRings.Central
end
