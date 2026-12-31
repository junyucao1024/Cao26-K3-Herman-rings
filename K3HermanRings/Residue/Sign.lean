module

public import K3HermanRings.Residue.Vertical
import Mathlib.Tactic

/-! # The two deck involutions negate the holomorphic form -/

public noncomputable section

namespace K3HermanRings.Residue

open Geometry Projective Cover Penteract Deck Set Filter
open scoped Topology

variable {s : Param} {j : CPhase → Surface s} {u : CPhase} {U : Set CPhase}

theorem orbit_frames (h : Good s) {p : Surface s} (hp : A h p ≠ p) :
    ∃ X Y, (Frame.mk X Y).param 0 = p.val ∧
      (Frame.mk (opposite X) Y).param 0 = (A h p).val := by
  have hh := pencil_proper h (valid_rep p.val.2)
  have hn : proj (rep p.val.1) ≠ proj (rep (A h p).val.1) := by
    rw [proj_rep,proj_rep]
    exact fun he => hp (Subtype.ext (Prod.ext he.symm (A_fixes h p)))
  have ht := hh.same_or_ne (valid_rep p.val.1) (valid_rep (A h p).val.1)
    p.property (A h p).property hn
  obtain ⟨n,hn⟩ := transversal (valid_rep p.val.2)
  refine ⟨⟨_,_,ht⟩,⟨_,_,hn⟩,?_,?_⟩ <;>
    simp [Frame.param,Frame.lift,project,opposite]
  rfl

theorem A_free (h : Good s) (hj : HolAt j u) (hp : A h (j u) ≠ j u) :
    omega (A h ∘ j) u = -omega j u := by
  obtain ⟨X,Y,he,he'⟩ := orbit_frames h hp
  have hv := vertical_formula h hj he
  have hv' := vertical_formula h (hj.post (A_regular h)) he'
  have ht : baseComponent Y ∘ (A h ∘ j) = baseComponent Y ∘ j := rfl
  rw [opposite_weight,ht,flip_vertical,← hv] at hv'
  apply mul_right_cancel₀ (jac_ne h hp he)
  rw [neg_mul,← hv',mul_neg,neg_neg]

theorem A_sign (h : Good s) (hj : Chart U j) (hu : u ∈ U) :
    omega (A h ∘ j) u = -omega j u := by
  by_contra hn
  have ht := hj.post (A h) (A_regular h) (by rw [symm_A]; exact A_regular h)
  have he : ∀ᶠ v in 𝓝 u, omega (A h ∘ j) v ≠ -omega j v :=
    ((analytic h ht hu).continuousAt.prodMk_nhds (analytic h hj hu).continuousAt.neg).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem hn)
  have hf := dense_free h (j u)
  rw [← hj.map_nhds hu,frequently_map] at hf
  obtain ⟨v,hv,hv',hv''⟩ := (hf.and_eventually (he.and (hj.domain.eventually_mem hu))).exists
  exact hv' (A_free h (hj.analytic v hv'') hv)

theorem switch_formula (h : Good s) (hj : HolAt j u) :
    omega (Deck.interchange s ∘ j) u = omega j u * flip.det := by
  obtain ⟨F,hf⟩ := some_frame (j u)
  let G := Frame.mk F.two F.one
  let k := Deck.interchange s ∘ j
  have hg : G.sees (k u).val := ⟨hf.2,hf.1⟩
  have he : G.sectionAt (transpose s) ∘ flip = F.sectionAt s :=
    funext fun _ => transpose_eqns s _ _
  have hr : G.readOn ∘ k = flip ∘ (F.readOn ∘ j) := rfl
  have hd : (G.J (transpose s) (G.readOn (k u))).comp flip = F.J s (F.readOn (j u)) := by
    have ht := fderiv_comp (F.readOn (j u)) (G.section_diff (transpose s) _) flip.differentiableAt
    rw [he,flip.fderiv] at ht
    exact ht.symm
  have ht : tangent G k u = flip.comp (tangent F j u) := by
    rw [tangent,hr,fderiv_comp u flip.differentiableAt (F.read_analytic hj hf).differentiableAt,
      flip.fderiv]
    rfl
  obtain ⟨L,hL⟩ := supplement (G.full_rank h.transpose (G.zero hg))
  apply mul_right_cancel₀ ((regular_iff _).mp hL)
  have hw : G.wt = F.wt := mul_comm _ _
  have ha : (L.prod (G.J (transpose s) (G.readOn (k u)))).comp flip =
      (L.comp flip).prod (F.J s (F.readOn (j u))) := by rw [← hd]; rfl
  have hv := formula h.transpose (hj.post (interchange_regular s)) hg L
  rw [hw,ht] at hv
  change omega k u * _ = _
  rw [hv,mul_assoc,mul_comm flip.det,← det_comp,ha,formula h hj hf]
  rfl

theorem B_sign (h : Good s) (hj : Chart U j) (hu : u ∈ U) :
    omega (B h ∘ j) u = -omega j u := by
  apply mul_right_cancel₀ flip_ne
  rw [← switch_formula h ((hj.analytic u hu).post (B_regular h)),neg_mul,← switch_formula h
    (hj.analytic u hu)]
  have ht : Chart U (Deck.interchange s ∘ j) :=
    hj.post (switch s) (interchange_regular s) (restore_regular s)
  exact A_sign h.transpose ht hu

theorem T_preserves (h : Good s) (hj : Chart U j) (hu : u ∈ U) :
    omega (T h ∘ j) u = omega j u := by
  have ht := hj.post (A h) (A_regular h) (by rw [symm_A]; exact A_regular h)
  exact (B_sign h ht hu).trans (by rw [A_sign h hj hu,neg_neg])

end K3HermanRings.Residue
end
