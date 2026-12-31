module

public import K3HermanRings.Orbit.Extension
import Mathlib.Tactic

/-! # Uniform one-step and block estimates -/

@[expose] public noncomputable section

namespace K3HermanRings.Orbit

open Projective Intersection K3HermanRings.Lattice Metric Filter Set Penteract
open scoped Topology

variable {s : Param} {p q : Surface s} {d b : Choice} {T : Surface s → Surface s}
  {L r : ℝ}

def Controls (T : Surface s → Surface s) (d b : Choice) (L : ℝ) (p : Surface s) :=
  ∀ q : Surface s, Close d p q L⁻¹ → Close b (T p) (T q) (L * ‖read d q - read d p‖)

theorem uniform_local (h : Good s) (ht : RegularMap T) (hp : Center d p)
    (htp : Center b (T p)) :
    ∃ W ∈ 𝓝 p, ∀ᶠ L in atTop, ∀ q ∈ W, Controls T d b L q := by
  obtain ⟨K,r,hr,hh⟩ := lipschitz ht hp.fit htp.fit
  have hr' : 0 < r/2 := half_pos hr
  have hw : ∀ᶠ q in 𝓝 p, Close d p q (r/2) := by
    filter_upwards [hp.fit.event h,(hp.fit.cont h).tendsto.eventually
      (closedBall_mem_nhds _ hr')] with q hq he
    exact ⟨hq,by simpa [dist_eq_norm] using he⟩
  refine ⟨_,hw,?_⟩
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop (r/2)⁻¹] with L hK hL
  intro q hq y hy
  change Close d p q (r/2) at hq
  have hs : L⁻¹ ≤ r/2 := by simpa using one_div_le_one_div_of_le (inv_pos.mpr hr') hL
  have hc : Close d p y r := by
    refine ⟨hy.1,?_⟩
    linarith [norm_sub_le_norm_sub_add_norm_sub (read d y) (read d q) (read d p),hy.2,hq.2]
  exact (hh q y (hq.mono (by linarith)) hc).mono
    (mul_le_mul_of_nonneg_right hK (norm_nonneg _))

theorem uniform_pair (h : Good s) (ht : RegularMap T) (d b : Choice) :
    ∀ᶠ L in atTop, ∀ p : Surface s, Center d p → Center b (T p) → Controls T d b L p := by
  let K := {p : Surface s | Center d p} ∩ T ⁻¹' {p | Center b p}
  have hc : IsCompact K := (centers h d).inter_right
    ((centers h b).isClosed.preimage ht.continuous)
  have he : ∀ᶠ L in atTop, ∀ p ∈ K, Controls T d b L p := by
    apply hc.induction_on (p := fun U => ∀ᶠ L in atTop, ∀ p ∈ U, Controls T d b L p)
    · simp
    · exact fun _ _ hu hv => hv.mono fun _ h p hp => h p (hu hp)
    · exact fun _ _ hu hv => (hu.and hv).mono fun _ h p hp =>
        hp.elim (h.1 p) (h.2 p)
    · intro p hp
      obtain ⟨W,hW,hh⟩ := uniform_local h ht hp.1 hp.2
      exact ⟨W,mem_nhdsWithin_of_mem_nhds hW,hh⟩
  exact he.mono fun _ hh p hp ht => hh p ⟨hp,ht⟩

structure Bound (T : Surface s → Surface s) (L : ℝ) : Prop where
  large : 1 ≤ L
  controls : ∀ ⦃d b p⦄, Center d p → Center b (T p) → Controls T d b L p

theorem uniform (h : Good s) (ht : RegularMap T) : ∃ L, Bound T L := by
  have he : ∀ᶠ L in atTop, ∀ d b, ∀ p : Surface s,
      Center d p → Center b (T p) → Controls T d b L p :=
    eventually_all.mpr fun d => eventually_all.mpr fun b => uniform_pair h ht d b
  obtain ⟨L,hL,hh⟩ := ((eventually_ge_atTop 1).and he).exists
  exact ⟨L,hL,fun _ _ _ hp ht => hh _ _ _ hp ht⟩

def select (p : Surface s) := (choose p).choose
theorem selected (p : Surface s) : Center (select p) p := (choose p).choose_spec

abbrev near (p q : Surface s) (r : ℝ) := Close (select p) p q r

theorem Bound.iterate (h : Bound T L) (n : ℕ) (hr : 0 ≤ r) (hs : L^n * r ≤ L⁻¹)
    (hp : near p q r) :
    near (T^[n] p) (T^[n] q) (L^n * r) := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    have hL := h.large
    have he : L^n * r ≤ L⁻¹ :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (Nat.le_succ n)) hr).trans hs
    have hh := ih he
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (h.controls (selected _) (selected _) _ (hh.mono he)).mono
      (mul_le_mul_of_nonneg_left hh.2 (by linarith))

end K3HermanRings.Orbit
end
