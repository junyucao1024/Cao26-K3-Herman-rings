module

public import K3HermanRings.Cover.BranchDerivative
import Mathlib.Tactic

/-!
# Smoothness of the branch divisor and density of the free orbits

A vanishing derivative in the two base directions would give a common
annihilator of the four columns of the Jacobian on the surface.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Geometry

open Projective Cover Model Deck Penteract Filter Set
open scoped Topology

namespace PairFrame

variable (G : PairFrame) (s : Param)

def branch (v : Vec) := branchValue s (G.lift v)

theorem first_pencil (t : ℂ) :
    pencil s (G.lift (t • basis 0)) =
      pencil s G.x + t • pencil s ![G.m 0,G.x 1] := by
  funext x z
  have hh := G.add_zero 0 t _ (pencil_bilinear (transpose s) ![x,z])
  simpa only [zero_add,lift_zero,dx,pencil,transpose_eqns] using! hh

theorem second_pencil (t : ℂ) :
    pencil s (G.lift (t • basis 1)) =
      pencil s G.x + t • pencil s ![G.x 0,G.m 1] := by
  funext x z
  have hh := G.add_one 0 t _ (pencil_bilinear (transpose s) ![x,z])
  simpa only [zero_add,lift_zero,dz,pencil,transpose_eqns] using! hh

variable {G s}

theorem smooth_branch (h : Good s) (hd : G.branch s 0 = 0) :
    ¬ HasFDerivAt (G.branch s) (0 : Vec →L[ℂ] ℂ) 0 := by
  intro hz
  have hv : Valid G.x := by simpa using G.valid 0
  have hf := pencil_proper h hv
  have hd' : disc (pencil s G.x) = 0 := by simpa only [branch,branchValue,lift_zero] using hd
  obtain ⟨w,hw,he⟩ := hf.toBilinear.has_point
  obtain ⟨m,hm⟩ := transversal hw
  have hl (v : Vec) : HasDerivAt (fun t : ℂ => G.branch s (t • v)) 0 0 := by
    have h₀ : HasFDerivAt (G.branch s) (0 : Vec →L[ℂ] ℂ) ((0:ℂ) • v) := by rwa [zero_smul]
    exact h₀.comp_hasDerivAt 0 ((hasDerivAt_id' (0:ℂ)).smul_const v)
  have hn : dz (pencil s G.x) w m ≠ 0 := hf.second_nonzero (hw 0) he (hm 1)
  apply no_annihilator h hw hv he hm G.good _ hn _ (det_self _)
  · unfold dx
    simp only [pencil,transpose_eqns]
    apply hf.first_variation hw he hd' hm (pencil s ![G.m 0,G.x 1])
    · intro t; rw [← first_pencil]; exact pencil_bilinear _ _
    · simpa only [branch,branchValue,first_pencil] using hl (basis 0)
  · unfold dz
    simp only [pencil,transpose_eqns]
    apply hf.first_variation hw he hd' hm (pencil s ![G.x 0,G.m 1])
    · intro t; rw [← second_pencil]; exact pencil_bilinear _ _
    · simpa only [branch,branchValue,second_pencil] using hl (basis 1)
  · rw [det_swap,show det _ _ = 0 from hf.jac_zero he hd' m,neg_zero]

end PairFrame

variable {s : Param}

theorem dense_free (h : Good s) (p : Surface s) : ∃ᶠ q in 𝓝 p, A h q ≠ q := by
  by_contra! hh
  have hp : A h p = p := hh.self_of_nhds
  have hc : Continuous (fun q : Surface s => q.val.2) := continuous_subtypeVal.snd
  have hn := hc.isClosedMap.eventually_nhds_fiber (p := fun q => A h q = q) p.val.2 (by
    intro q hq
    have he : q ∈ ({p,A h p} : Set _) := by rw [← A_fiber h p]; exact hq
    have : q = p := by simpa [hp] using he
    exact this.symm ▸ hh)
  obtain ⟨m,hm⟩ := transversal (valid_rep p.val.2)
  let G : PairFrame := ⟨_,_,hm⟩
  have ht : Tendsto (proj ∘ G.lift) (𝓝 0) (𝓝 p.val.2) := by
    have ht' := (proj_cont (G.valid 0)).tendsto.comp (G.lift_diff.continuous.tendsto 0)
    simpa [G] using ht'
  have he : G.branch s =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [ht.eventually hn] with u hu
    obtain ⟨q,hq⟩ := projection_surjective s (proj (G.lift u))
    exact (deck_fixed h (G.valid u) hq).mp (hu q hq)
  exact PairFrame.smooth_branch h he.self_of_nhds
    (he.hasFDerivAt_iff.mpr (hasFDerivAt_const _ _))

end K3HermanRings.Geometry
end
