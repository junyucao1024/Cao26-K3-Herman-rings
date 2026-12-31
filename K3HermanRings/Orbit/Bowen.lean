module

public import K3HermanRings.Orbit.Mass
public import Mathlib.Dynamics.TopologicalEntropy.NetEntropy
import Mathlib.Tactic

/-!
# Uniform volume inside a Bowen ball

A Lebesgue number for the surface atlas deals with time zero.
Uniform continuity on the two compact line charts deals with
all other times, with the same radius for all orbit lengths.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Orbit

open Projective Intersection Metric Set Filter K3HermanRings.Lattice Penteract Monotonicity
  MeasureTheory Dynamics Deck Geometry
open scoped Real Topology

variable {X : Type} [MetricSpace X]

def relation (X : Type) [MetricSpace X] (ε : ℝ) : SetRel X X := {p | dist p.1 p.2 < ε}

def bowen (T : X → X) (ε : ℝ) (n : ℕ) (p : X) :=
  {q | ∀ k < n, dist (T^[k] q) (T^[k] p) < ε}

theorem bowen_eq (T : X → X) (ε : ℝ) (n : ℕ) (p : X) :
    bowen T ε n p = (dynEntourage T (relation X ε) n).inv.ball p := by
  ext q
  change _ ↔ (p,q) ∈ dynEntourage T (relation X ε) n
  rw [mem_dynEntourage]
  exact forall_congr' fun k => forall_congr' fun _ => by simp only [relation,mem_ofPred_eq,dist_comm]

theorem bowen_open {T : X → X} (ht : Continuous T) (ε : ℝ) (n : ℕ) (p : X) :
    IsOpen (bowen T ε n p) := by
  have he : bowen T ε n p = ⋂ k : Fin n, T^[k.val] ⁻¹' ball (T^[k.val] p) ε := by
    ext q
    simp [bowen,Fin.forall_iff,mem_ball]
  rw [he]
  exact isOpen_iInter_of_finite fun _ => isOpen_ball.preimage (ht.iterate _)

variable {s : Param} (h : Good s) {ε : ℝ}

include h in
theorem atlas_radius :
    ∃ r > 0, ∀ p : Surface s, ∃ U j, Chart U j ∧ ball p r ⊆ j '' U := by
  choose V f x hx hj he using atlas h
  have hu : (univ : Set (Surface s)) ⊆ ⋃ p, f p '' V p :=
    fun p _ => mem_iUnion.mpr ⟨p,x p,hx p,he p⟩
  obtain ⟨r,hr,hh⟩ := lebesgue_number_lemma_of_metric isCompact_univ (fun p => (hj p).open_image) hu
  refine ⟨r,hr,fun p => ?_⟩
  obtain ⟨q,hq⟩ := hh _ (mem_univ p)
  exact ⟨_,_,hj q,hq⟩

theorem uniform_mass (he : 0 < ε) :
    ∃ δ > 0, ∀ n : ℕ, 0 < n → ∀ p : Surface s,
      δ ≤ (4 * (n:ℝ))^2 * ∫ q in bowen (T h) ε n p,
        content h (graphPencils h n) q ∂Volume.area h := by
  obtain ⟨a,ha,hat⟩ := atlas_radius h
  obtain ⟨b,hb,hh⟩ := from_affine (lt_min ha he)
  let r := min b 1
  have hr : 0 < r := lt_min hb one_pos
  have hv := unit_pos
  refine ⟨(r^2)^2 * unitVolume / 3240000,by positivity,?_⟩
  intro n hn p
  let P := graphPencils h n
  choose c hc using fun i => pick (P i p)
  have hp : inside P c p := hc
  have hsub (q) (hq : q ∈ chunk P c p r) (k : ℕ) (hk : k < n) :
      dist ((T h)^[k] q) ((T h)^[k] p) < min a ε := by
    refine (dist_iff _ _ (lt_min ha he)).mpr fun i => ?_
    let l : Fin n × Ax := (⟨k,hk⟩,i)
    have hq' := hh _ _ _ (hp l) (hq.1 l) ((chunk_dist hr hq l).trans (min_le_left _ _))
    simpa only [P,graph_apply,l] using hq'
  obtain ⟨U,j,hj,hin⟩ := hat p
  have hs : chunk P c p r ⊆ j '' U :=
    fun q hq => hin (mem_ball.mpr ((hsub q hq 0 hn).trans_le (min_le_left _ _)))
  obtain ⟨x,hx,hx'⟩ := hin (mem_ball_self ha)
  have hm : ∃ i l, Calculus.jac (centered P c p j i) (centered P c p j l) x ≠ 0 := by
    rw [← hx']
    exact graph_minor h hj hx hn (by rw [hx']; exact hp.valid)
  have ht := chunk_mass h hr (min_le_right _ _) hp hj hx hx' hs hm
  rw [Fintype.card_prod,Fintype.card_fin,show Fintype.card Ax = 4 from Fintype.card_fin _,Nat.cast_mul,
    Nat.cast_ofNat,mul_comm (n:ℝ) 4,mul_assoc] at ht
  rw [div_le_iff₀ (by norm_num),mul_comm _ 3240000]
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hi := (content_cont h P).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := Volume.area h)
  exact setIntegral_mono_set hi.integrableOn (Eventually.of_forall (content_nonneg h P))
    (Eventually.of_forall fun q hq k hk => (hsub q hq k hk).trans_le (min_le_right _ _))

end K3HermanRings.Orbit
end
