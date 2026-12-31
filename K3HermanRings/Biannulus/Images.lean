module

public import K3HermanRings.Cover.Deck
public import K3HermanRings.Projective.Angles
public import K3HermanRings.Graph.Lifts
import Mathlib.Tactic

/-! # Descent of both parametrizations to one common biannulus -/

@[expose] public noncomputable section

namespace K3HermanRings.Graph.Selected

open Model Projective Deck Set
open scoped Real

variable (D : Selected)

def radius := 2 * π * D.r
def domain := annuli D.radius
def lowPair (z : CPhase) : Ambient := (dirs (D.x z),dirs (D.y z))
def highPair (z : CPhase) : Ambient := (dirs (D.advance z),dirs (D.y z))

theorem radius_pos : 0 < D.radius := by unfold radius; exact mul_pos (by positivity) D.pos
theorem core_mem : core ⊆ D.domain := core_sub D.radius_pos
theorem domain_open : IsOpen D.domain := annuli_open _
theorem domain_image : wind '' Strip D.r = D.domain := annuli_image _
theorem wind_mem {z : CPhase} (hz : z ∈ Strip D.r) : wind z ∈ D.domain := (wind_iff _ _).mpr hz

variable {z w : CPhase}

theorem low_mem (hz : z ∈ Strip D.r) : D.lowPair z ∈ locus D.s :=
  (dirs_locus _ _ _).mpr (D.lift_lo hz)

theorem high_mem (hz : z ∈ Strip D.r) : D.highPair z ∈ locus D.s :=
  (dirs_locus _ _ _).mpr (D.lift_hi hz)

theorem low_periodic (hw : w ∈ Strip D.r) (he : wind z = wind w) : D.lowPair z = D.lowPair w := by
  obtain ⟨k,rfl⟩ := (wind_eq _ _).mp he
  rw [lowPair,D.x_period hw,D.y_period hw,dirs_turn,dirs_turn]
  rfl

theorem pair_ne (hz : z ∈ Strip D.r) (hw : w ∈ Strip D.r) : D.lowPair z ≠ D.highPair w := by
  intro he
  exact D.separate hz hw (wind_sub_cancel ((dirs_eq _ _).mp (congrArg Prod.fst he))
    ((dirs_eq _ _).mp (congrArg Prod.snd he)))

theorem low_log {u : CPhase} (hu : u ∈ D.domain) : logarithm u ∈ Strip D.r := by
  rw [← wind_iff,wind_log (annuli_nonvanishing hu)]
  exact hu

open Classical in
def j₀ (u : CPhase) : Surface D.s :=
  if hu : u ∈ D.domain then ⟨D.lowPair (logarithm u),D.low_mem (D.low_log hu)⟩
  else ⟨D.lowPair (cpx 0),D.low_mem (cpx_mem D.pos 0)⟩

def j₁ (u : CPhase) : Surface D.s := A D.good_s (D.j₀ u)

theorem j₀_val (hz : z ∈ Strip D.r) : (D.j₀ (wind z)).val = D.lowPair z := by
  rw [j₀,dite_eq_left (D.wind_mem hz)]
  exact D.low_periodic hz (wind_log (wind_nonvanishing _))

theorem j₁_val (hz : z ∈ Strip D.r) : (D.j₁ (wind z)).val = D.highPair z := by
  let q : Surface D.s := ⟨D.highPair z,D.high_mem hz⟩
  have he : (D.j₀ (wind z)).val.2 = q.val.2 := by rw [D.j₀_val hz]; rfl
  have hn : D.j₀ (wind z) ≠ q := by
    intro hh
    exact D.pair_ne hz hz ((D.j₀_val hz).symm.trans (congrArg Subtype.val hh))
  exact congrArg Subtype.val (A_flips D.good_s he hn)

theorem different {u v : CPhase} (hu : u ∈ D.domain) (hv : v ∈ D.domain) :
    D.j₀ u ≠ D.j₁ v := by
  rw [← D.domain_image] at hu hv
  obtain ⟨z,hz,rfl⟩ := hu
  obtain ⟨w,hw,rfl⟩ := hv
  intro he
  have hh := congrArg Subtype.val he
  rw [D.j₀_val hz,D.j₁_val hw] at hh
  exact D.pair_ne hz hw hh

theorem j₀_inj : InjOn D.j₀ D.domain := by
  rw [← D.domain_image]
  rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ he
  have hh := congrArg Subtype.val he
  rw [D.j₀_val hz,D.j₀_val hw] at hh
  exact D.x_inj hz hw ((dirs_eq _ _).mp (congrArg Prod.fst hh))

theorem j₁_inj : InjOn D.j₁ D.domain :=
  (A D.good_s).injective.comp_injOn D.j₀_inj

theorem j₀_real (x : Phase) : D.j₀ (wind (cpx x)) ∈ realLocus D.s := by
  rw [realLocus,mem_ofPred_eq,D.j₀_val (cpx_mem D.pos _)]
  simp [lowPair,D.x_real,D.y_real]

theorem j₁_real (x : Phase) : D.j₁ (wind (cpx x)) ∈ realLocus D.s :=
  (A_regular D.good_s).maps_real (D.j₀_real x)

theorem j₀_step (hz : z ∈ Strip D.r) :
    T D.good_s (D.j₀ (wind z)) = D.j₀ (wind (z + cpx D.a)) := by
  have hw := strip_rot hz D.a
  change B D.good_s (D.j₁ (wind z)) = _
  apply B_flips
  · rw [D.j₁_val hz,D.j₀_val hw]
    rfl
  · exact (D.different (D.wind_mem hw) (D.wind_mem hz)).symm

theorem j₁_step (hz : z ∈ Strip D.r) :
    T D.good_s (D.j₁ (wind z)) = D.j₁ (wind (z + cpx (-D.a))) := by
  have he := D.j₀_step (strip_rot hz (-D.a))
  rw [cpx_neg,neg_add_cancel_right] at he
  rw [j₁,reverses,j₁,cpx_neg,← (T D.good_s).symm_apply_eq.mpr he.symm]

theorem both_real :
    realLocus D.s = D.j₀ '' core ∪ D.j₁ '' core := by
  ext p
  constructor
  · intro hp
    obtain ⟨x,hx⟩ := (dirs_real p.val.1).mp hp.1
    obtain ⟨u,hu⟩ := D.onto x
    obtain ⟨v,hv⟩ := D.advance_onto x
    have h₀ : (D.j₀ (wind (cpx u))).val.1 = p.val.1 := by
      rw [D.j₀_val (cpx_mem D.pos _), lowPair]
      exact (congrArg dirs hu).trans hx
    have h₁ : (D.j₁ (wind (cpx v))).val.1 = p.val.1 := by
      rw [D.j₁_val (cpx_mem D.pos _),highPair]
      exact (congrArg dirs hv).trans hx
    by_cases he : D.j₀ (wind (cpx u)) = p
    · exact Or.inl ⟨_,wind_core u,he⟩
    · have hn := D.different (D.core_mem (wind_core u)) (D.core_mem (wind_core v))
      exact Or.inr ⟨_,wind_core v,(B_flips D.good_s (h₀.trans h₁.symm) hn).symm.trans
        (B_flips D.good_s h₀ he)⟩
  · rw [← core_image]
    rintro (⟨_,⟨x,rfl⟩,rfl⟩|⟨_,⟨x,rfl⟩,rfl⟩)
    · exact D.j₀_real x
    · exact D.j₁_real x

end K3HermanRings.Graph.Selected
end
