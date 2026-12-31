module

public import K3HermanRings.Herman.Step
public import KAM.Apost.Telescope
import Mathlib.Tactic

/-! # A sequence of corrected embeddings and its simultaneous limits -/

@[expose] public noncomputable section

namespace K3HermanRings.Herman

open Filter Set KAM
open scoped Topology

variable {ρ γ : ℝ} {a : Phase} {p : Field2}

def scale (ρ : ℝ) (n : ℕ) := ρ / 16 * (1 / 2) ^ n

@[simp] theorem scale_zero (ρ : ℝ) : scale ρ 0 = ρ/16 := by simp [scale]

theorem scale_succ (ρ : ℝ) (n : ℕ) : scale ρ (n+1) = scale ρ n / 2 := by
  unfold scale
  rw [pow_succ]
  ring

theorem summable_scale (ρ : ℝ) : Summable (scale ρ) :=
  (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num)).mul_left (ρ/16)

structure Iteration (ρ γ : ℝ) (a : Phase) (p : Field2) (u : ℕ → Field2)
    (t : ℕ → CPhase) : Prop where
  approx : ∀ n, Approx ρ γ a p (scale ρ n) (u n) (t n)
  near : ∀ n, Near ρ (scale ρ n) (u n) (t n) (u (n+1)) (t (n+1))

theorem Input.iterate (H : Input ρ γ a p) : ∃ u t, Iteration ρ γ a p u t := by
  let X (n : ℕ) := {w : Field2 × CPhase // Approx ρ γ a p (scale ρ n) w.1 w.2}
  have h : ∀ n, ∀ x : X n, ∃ y : X (n+1),
      Near ρ (scale ρ n) x.val.1 x.val.2 y.val.1 y.val.2 := by
    intro n x
    obtain ⟨u',t',hu',hn⟩ := x.property.next H
    exact ⟨⟨(u',t'), by rw [scale_succ]; exact hu'⟩, hn⟩
  choose step hstep using h
  let x₀ : X 0 := ⟨(0,0), by rw [scale_zero]; exact H.initial⟩
  let seq : ∀ n : ℕ, X n := fun n => Nat.rec (motive := X) x₀ step n
  exact ⟨fun n => (seq n).val.1, fun n => (seq n).val.2,
    fun n => (seq n).property, fun n => hstep n (seq n)⟩

variable {u : ℕ → Field2} {t : ℕ → CPhase}

theorem Iteration.limit (I : Iteration ρ γ a p u t) :
    ∃ U : Field2, ∃ T : CPhase, Tendsto t atTop (𝓝 T) ∧
      DifferentiableOn ℂ U (Strip (ρ/2)) ∧
      (∀ z ∈ Strip (ρ/2), Tendsto (fun n => u n z) atTop (𝓝 (U z))) ∧
      (∀ z ∈ Strip (ρ/2), Tendsto (fun n => fderiv ℂ (u n) z) atTop (𝓝 (fderiv ℂ U z))) := by
  have hU := Apost.tendstoUniformlyOn_telescope (f := u) (S := Strip (ρ/2))
    (summable_scale ρ) (fun n => (I.near n).val)
  have hT := Apost.tendstoUniformlyOn_telescope (f := fun n (_ : Unit) => t n) (S := univ)
    (summable_scale ρ) (fun n _ _ => (I.near n).ctr)
  have hD := Apost.tendstoUniformlyOn_telescope (f := fun n => fderiv ℂ (u n)) (S := Strip (ρ/2))
    (summable_scale ρ) (fun n => (I.near n).der)
  obtain ⟨hh,he⟩ := KAM.uniform_limits (K₀ := fun z => u 0 z + ∑' n, (u (n+1) z - u n z))
    (K := u) (strip_open (ρ/2))
    (fun n => ((I.approx n).regular.mono (by unfold width; linarith [(I.approx n).pos])).hol)
    (fun _ hz => hU.tendsto_at hz) hD
  refine ⟨_, _, hT.tendsto_at (mem_univ ()), hh, fun _ hz => hU.tendsto_at hz, ?_⟩
  intro z hz
  rw [he z hz]
  exact hD.tendsto_at hz

end K3HermanRings.Herman
end
