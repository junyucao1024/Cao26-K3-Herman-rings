module

public import K3HermanRings.Green.Exchange
import Mathlib.Tactic

/-! # Transferring the derivatives to a smooth test function -/

@[expose] public noncomputable section

namespace K3HermanRings.Green

open Projective Geometry Model Penteract Deck Intersection Pencil Set Filter Calculus MeasureTheory
  K3HermanRings.Lattice Residue Volume Picard
open scoped Topology Real ContDiff

variable {s : Param}

open Metric

variable (h : Good s) (P : Pencil s) {F G B : Surface s → ℝ}

def dual (h : Good s) (P : Pencil s) (hF : Smooth F) (G : Surface s → ℝ) :=
  ∫ p, G p * Form.coeff h (ddc hF) P p ∂area h

theorem dual_cont (hF : Smooth F) (hG : Continuous G) :
    Continuous (fun p => G p * Form.coeff h (ddc hF) P p) := hG.mul (Form.coeff_cont _ _ _)

theorem dual_local (hF : Smooth F) (hG : Smooth G)
    {K U : Set CPhase} {j : CPhase → Surface s} {i : Digit}
    (hk : IsCompact K) (hj : Chart U j) (hs : K ⊆ U)
    (hi : ∀ x ∈ K, (P (j x)).rep i ≠ 0) (hz : ∀ p ∉ j '' K, F p = 0) :
    dual h P hF G = dual h P hG F := by
  have hc := (hk.image_of_continuousOn (hj.continuousOn.mono hs)).isClosed
  have hz' (p) (hp : p ∉ j '' K) : G p * Form.coeff h (ddc hF) P p = 0 := by
    rw [exact_outside h P hF hc hz _ hp,mul_zero]
  have hz'' (p) (hp : p ∉ j '' K) : F p * Form.coeff h (ddc hG) P p = 0 := by
    rw [hz p hp,zero_mul]
  have he := exchange (g := P.localFun j i) (F := F ∘ j) (G := G ∘ j)
    cd_density hk hj.domain hs
    (fun _ hx => P.hol (hj.analytic _ (hs hx)) (hi _ hx))
    (fun _ hx => hF hj (hs hx)) (fun _ hx => hG hj (hs hx)) (by
      intro x hx
      apply hz
      rintro ⟨y,hy,hy'⟩
      exact hx.2 (hj.inj (hs hy) hx.1 hy' ▸ hy))
  rw [dual,dual,← setIntegral_eq_integral_of_forall_compl_eq_zero hz',
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz'',
    image_integral_real h hj hk.measurableSet hs (dual_cont h P hF (hG.cont h)).continuousOn,
    image_integral_real h hj hk.measurableSet hs (dual_cont h P hG (hF.cont h)).continuousOn]
  refine Eq.trans ?_ (he.trans (Eq.symm ?_)) <;> apply setIntegral_congr_fun hk.measurableSet <;>
    intro x hx <;> dsimp only <;> rw [mul_left_comm,Form.product h _ P hj (hs hx) (hi _ hx)] <;> rfl

theorem coeff_add (hF : Smooth F) (hG : Smooth G) (p : Surface s) :
    Form.coeff h (ddc (hF.add hG)) P p = Form.coeff h (ddc hF) P p +
      Form.coeff h (ddc hG) P p := by
  obtain ⟨U,j,x,hx,hj,rfl⟩ := atlas h p
  apply mul_left_cancel₀ (sq_pos h hj hx).ne'
  have hi := digit_ne (P (j x))
  rw [mul_add,Form.product h _ P hj hx hi,Form.product h _ P hj hx hi,
    Form.product h _ P hj hx hi,← mul_add]
  exact congrArg _ (lap_add (hF hj hx) (hG hj hx) _)

theorem dual_swap (hF : Smooth F) (hG : Smooth G) : dual h P hF G = dual h P hG F := by
  refine localize h (fun {F} hf => dual h P hf G = dual h P hG F) ?_ ?_ ?_ hF
  · have he := exact_outside h P (Smooth.const 0) isClosed_empty (fun _ _ => rfl)
    simp [dual,show Form.coeff h (ddc (Smooth.const 0)) P = 0 from
      funext fun p => he p (notMem_empty _)]
  · intro A B hA hB hea heb
    have hi {F G : Surface s → ℝ} (hF : Smooth F) (hG : Smooth G) :
        Integrable (fun p => G p * Form.coeff h (ddc hF) P p) (area h) :=
      (dual_cont h P hF (hG.cont h)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [dual,coeff_add h P hA hB,mul_add,Pi.add_apply,add_mul] at hea heb ⊢
    rw [integral_add (hi hA hG) (hi hB hG),integral_add (hi hG hA) (hi hG hB),hea,heb]
  intro p
  obtain ⟨U,j,x,hx,hj,rfl⟩ := atlas h p
  have hi := digit_ne (P (j x))
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem (hj.domain.mem_nhds hx)
    (((P.cont h).continuousAt.comp (hj.analytic _ hx).cont).preimage_mem_nhds
      (Projective.nonvanishing hi)))
  refine ⟨j '' closedBall x r,?_,?_⟩
  · rw [← hj.map_nhds hx]
    exact image_mem_map (closedBall_mem_nhds _ hr)
  intro A hA hz
  exact dual_local h P hA hG (isCompact_closedBall x r) hj (hb.trans inter_subset_left)
    (fun _ hy => (hb hy).2) hz

end K3HermanRings.Green
end
