module

public import K3HermanRings.Phase.Rotation
public import TauCeti.NumberTheory.DiophantineApproximation.Kronecker
import Mathlib.Tactic

/-! # Nonresonance and density of the generated rotation group -/

public noncomputable section

namespace K3HermanRings

open Filter Set Metric
open scoped Topology

variable {γ : ℝ} {a : Phase}

theorem DC.irrational (h : DC γ a) (hg : 0 < γ) (x : ℤ × Mode)
    (he : (x.1:ℝ) + ∑ i, (x.2 i : ℝ) * a i = 0) : x = 0 := by
  have hk : x.2 = 0 := by
    by_contra hn
    have hp := (DC_iff _ _).mp h x.2 hn (-x.1)
    have he' : pairing x.2 a - ((-x.1:ℤ):ℝ) = 0 := by
      rw [pairing,Int.cast_neg,sub_neg_eq_add,add_comm]
      exact he
    rw [he',abs_zero] at hp
    exact (div_pos hg (pow_pos (norm_pos_iff.mpr hn) 3)).not_ge hp
  exact Prod.ext (by simpa [hk] using he) hk

theorem DC.not_periodic (h : DC γ a) (hg : 0 < γ) {n : ℤ} (hn : n ≠ 0) :
    n • tor a ≠ 0 := by
  intro he
  let k : Mode := Pi.single 0 n
  have hk : k ≠ 0 := by simp [k,hn]
  have hz : dotMod k (tor a) = 0 := by
    simpa [dotMod,k,Pi.single_apply,Fin.sum_univ_two] using congrFun he 0
  have hp := h k hk
  rw [hz,norm_zero] at hp
  exact (div_pos hg (pow_pos (norm_pos_iff.mpr hk) 3)).not_ge hp

theorem tor_int (k : Mode) : tor (fun i => (k i : ℝ)) = 0 := by
  funext i
  have he : (k i : ℝ) = k i • (1:ℝ) := by simp
  simp only [tor,he,AddCircle.coe_zsmul,AddCircle.coe_period,smul_zero,Pi.zero_apply]

theorem tor_mult (k : Mode) (a : Phase) (n : ℕ) :
    tor (fun i => a i * n - k i) = (n:ℤ) • tor a := by
  have he : (fun i => a i * n - k i) = n • a - (fun i => (k i:ℝ)) := by
    ext i; simp [nsmul_eq_mul,mul_comm]
  rw [he,tor_sub,tor_int,sub_zero,natCast_zsmul]
  exact funext fun i => AddCircle.coe_nsmul _

theorem DC.cluster (h : DC γ a) (hg : 0 < γ) (b : TwoTorus) :
    MapClusterPt b atTop (fun n : ℕ => (n:ℤ) • tor a) := by
  obtain ⟨x,rfl⟩ := surjective_tor b
  rw [mapClusterPt_iff_frequently]
  intro U hU
  obtain ⟨ε,he,hb⟩ := Metric.mem_nhds_iff.mp (continuous_tor.continuousAt.preimage_mem_nhds hU)
  have hk := TauCeti.kronecker_approximation_nat (h.irrational hg) x (half_pos he)
  apply (Nat.frequently_atTop_iff_infinite.mpr hk).mono
  rintro n ⟨k,hk⟩
  rw [← tor_mult k]
  apply hb
  rw [mem_ball,dist_eq_norm]
  exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (half_pos he).le).mpr hk) (half_lt_self he)

theorem DC.approximate (h : DC γ a) (hg : 0 < γ) (b : TwoTorus) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (fun n => (k n:ℤ) • tor a) atTop (𝓝 b) :=
  (h.cluster hg b).tendsto_subseq

theorem DC.dense (h : DC γ a) (hg : 0 < γ) :
    DenseRange (fun n : ℕ => (n:ℤ) • tor a) := by
  intro b
  obtain ⟨k,_,hk⟩ := h.approximate hg b
  exact mem_closure_of_tendsto hk (Eventually.of_forall fun n => ⟨k n,rfl⟩)

end K3HermanRings
end
