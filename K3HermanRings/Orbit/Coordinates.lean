module

public import K3HermanRings.Orbit.Line
public import K3HermanRings.Geometry.Inverse
import Mathlib.Tactic

/-! # Affine charts for the four ambient projections -/

@[expose] public noncomputable section

namespace K3HermanRings.Orbit

open Projective Intersection Metric Set Filter K3HermanRings.Lattice Penteract
open scoped Topology

abbrev Choice := Ax → Digit
abbrev Space := Ax → ℂ

variable {s : Param} {p q : Surface s} {d : Choice} {ε : ℝ}

def Fit (d : Choice) (p : Surface s) := ∀ i, (H s i p).rep (d i) ≠ 0

def Center (d : Choice) (p : Surface s) := ∀ i, H s i p ∈ box (d i) 1

def read (d : Choice) (p : Surface s) : Space := fun i => affine (d i) (H s i p)

def lift (d : Choice) (z : Space) : Lift :=
  (![vec (d 0) (z 0),vec (d 2) (z 2)],![vec (d 1) (z 1),vec (d 3) (z 3)])

def Close (d : Choice) (p q : Surface s) (r : ℝ) :=
  Fit d q ∧ ‖read d q - read d p‖ ≤ r

theorem Center.fit (hp : Center d p) : Fit d p := fun i => (box_iff.mp (hp i)).1
theorem Center.bound (hp : Center d p) (i : Ax) : ‖read d p i‖ ≤ 1 := (box_iff.mp (hp i)).2

theorem choose (p : Surface s) : ∃ d, Center d p := by
  choose d hd using fun i => pick (H s i p)
  exact ⟨d,hd⟩

theorem Close.le (h : Close d p q ε) (i : Ax) :
    ‖read d q i - read d p i‖ ≤ ε := (norm_le_pi_norm (read d q - read d p) i).trans h.2

theorem Close.mono (h : Close d p q ε) {r : ℝ} (hr : ε ≤ r) :
    Close d p q r := ⟨h.1,h.2.trans hr⟩

theorem close_iff (he : 0 ≤ ε) :
    Close d p q ε ↔ Fit d q ∧ ∀ i, ‖read d q i - read d p i‖ ≤ ε :=
  and_congr_right' (pi_norm_le_iff_of_nonneg he)

theorem dist_iff (p q : Surface s) (he : 0 < ε) :
    dist p q < ε ↔ ∀ i, dist (H s i p) (H s i q) < ε := by
  rw [Subtype.dist_eq,Prod.dist_eq,max_lt_iff,dist_pi_lt_iff he,dist_pi_lt_iff he]
  constructor
  · intro h i
    fin_cases i
    · exact h.1 0
    · exact h.2 0
    · exact h.1 1
    · exact h.2 1
  intro h
  constructor
  · intro i
    fin_cases i
    · exact h 0
    · exact h 2
  · intro i
    fin_cases i
    · exact h 1
    · exact h 3

theorem close_of_dist (he : 0 < ε) :
    ∃ δ > 0, ∀ ⦃s : Param⦄ ⦃p q : Surface s⦄ ⦃d⦄, Center d p → dist q p < δ → Close d p q ε := by
  obtain ⟨δ,hd,hh⟩ := to_affine he
  refine ⟨δ,hd,?_⟩
  intro s p q d hp h
  have hv i := hh _ _ _ (hp i) ((dist_iff _ _ hd).mp h i)
  exact (close_iff he.le).mpr ⟨fun i => (hv i).1,fun i => (hv i).2.le⟩

theorem dist_of_close (he : 0 < ε) :
    ∃ δ > 0, ∀ ⦃s : Param⦄ ⦃p q : Surface s⦄ ⦃d⦄, Center d p → Close d p q δ → dist q p < ε := by
  obtain ⟨δ,hd,hh⟩ := from_affine he
  refine ⟨δ,hd,?_⟩
  intro s p q d hp h
  exact (dist_iff _ _ he).mpr fun i => hh _ _ _ (hp i) (h.1 i) (h.le i)

theorem lift_hol (d : Choice) (z : Space) : AnalyticAt ℂ (lift d) z := by
  have hd : Differentiable ℂ (lift d) := by
    apply Differentiable.prodMk <;> apply differentiable_pi.mpr <;>
      intro i <;> fin_cases i <;> simp [vec] <;> fun_prop
  exact hd.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ _ (mem_univ _)

theorem Fit.rep (hp : Fit d p) : Represents (lift d (read d p)) p := by
  refine ⟨fun i => ?_,fun i => ?_,Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · fin_cases i <;> exact vec_ne _ _
  · fin_cases i <;> exact vec_ne _ _
  · fin_cases i
    · exact line_affine (hp 0)
    · exact line_affine (hp 2)
  · fin_cases i
    · exact line_affine (hp 1)
    · exact line_affine (hp 3)

theorem Fit.event (h : Good s) (hp : Fit d p) : ∀ᶠ q in 𝓝 p, Fit d q :=
  eventually_all.mpr fun i => ((H s i).cont h).continuousAt.tendsto.eventually
    (nonvanishing (hp i))

theorem Fit.cont (h : Good s) (hp : Fit d p) : ContinuousAt (read d) p :=
  continuousAt_pi.mpr fun i => (affine_cont (hp i)).comp ((H s i).cont h).continuousAt

theorem centers (h : Good s) (d : Choice) : IsCompact {p : Surface s | Center d p} := by
  unfold Center
  rw [ofPred_forall]
  exact (isClosed_iInter fun i => (compact_box _ _).isClosed.preimage ((H s i).cont h)).isCompact

end K3HermanRings.Orbit
end
