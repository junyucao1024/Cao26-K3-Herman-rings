module

public import K3HermanRings.Dynamics.Realization
import Mathlib.Tactic

/-! # The two real connected components and their torus coordinates -/

@[expose] public noncomputable section

namespace K3HermanRings

open Set

namespace Linearizes

variable {s : Param} {r : ℝ} {a : TwoTorus} {j : CPhase → Surface s}
  {T : Surface s ≃ₜ Surface s} (h : Linearizes T r a j)

include h in
theorem torus_continuous : Continuous (j ∘ phaseExp) :=
  continuous_iff_continuousAt.mpr fun b => (h.chart.analytic _
    (core_sub h.pos (phaseExp_mem b))).cont.comp phaseExp_cont.continuousAt

include h in
theorem torus_injective : Function.Injective (j ∘ phaseExp) := by
  intro x y he
  exact phaseExp_injective (h.chart.inj (core_sub h.pos (phaseExp_mem x))
    (core_sub h.pos (phaseExp_mem y)) he)

include h in
theorem torus_step (x : TwoTorus) : T (j (phaseExp x)) = j (phaseExp (x+a)) := by
  rw [h.step _ (core_sub h.pos (phaseExp_mem x)), spin_phase]

def torus : TwoTorus ≃ₜ ↥(j '' core) := by
  let f : TwoTorus → ↥(j '' core) := fun x => ⟨j (phaseExp x),_,phaseExp_mem x,rfl⟩
  have hb : Function.Bijective f := by
    refine ⟨fun _ _ he => h.torus_injective (congrArg Subtype.val he),?_⟩
    rintro ⟨_,u,hu,rfl⟩
    rw [← phaseExp_range] at hu
    obtain ⟨x,rfl⟩ := hu
    exact ⟨x,rfl⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb)
    (h.torus_continuous.subtype_mk _)

@[simp] theorem torus_val (x : TwoTorus) : (h.torus x).val = j (phaseExp x) := rfl

theorem torus_conjugacy (x : TwoTorus) : T (h.torus x).val = (h.torus (x+a)).val :=
  h.torus_step x

end Linearizes

namespace Realization

variable (R : Realization)

theorem M₀_eq : R.M₀ = realLocus R.s ∩ R.W₀ := by
  rw [R.real_eq]
  exact Subset.antisymm (subset_inter subset_union_left R.M₀_sub) fun _ h =>
    h.1.elim id (fun h' => (disjoint_left.mp R.disjoint h.2 (R.M₁_sub h')).elim)

theorem M₁_eq : R.M₁ = realLocus R.s ∩ R.W₁ := by
  rw [R.real_eq]
  exact Subset.antisymm (subset_inter subset_union_right R.M₁_sub) fun _ h =>
    h.1.elim (fun h' => (disjoint_left.mp R.disjoint (R.M₀_sub h') h.2).elim) id

theorem component₀ {p : Surface R.s} (hp : p ∈ R.M₀) :
    connectedComponentIn (realLocus R.s) p = R.M₀ := by
  have h := connectedComponentIn_subset (realLocus R.s) p
  have hm : R.M₀ ⊆ realLocus R.s := by rw [R.real_eq]; exact subset_union_left
  refine Subset.antisymm ?_ (R.first.real_connected.2.subset_connectedComponentIn hp hm)
  rw [R.M₀_eq]
  exact subset_inter h (isPreconnected_connectedComponentIn.subset_left_of_subset_union
    R.open₀ R.open₁ R.disjoint (h.trans R.real_covered)
    ⟨p,mem_connectedComponentIn (hm hp),R.M₀_sub hp⟩)

theorem component₁ {p : Surface R.s} (hp : p ∈ R.M₁) :
    connectedComponentIn (realLocus R.s) p = R.M₁ := by
  have h := connectedComponentIn_subset (realLocus R.s) p
  have hm : R.M₁ ⊆ realLocus R.s := by rw [R.real_eq]; exact subset_union_right
  refine Subset.antisymm ?_ (R.second.real_connected.2.subset_connectedComponentIn hp hm)
  rw [R.M₁_eq]
  have he := R.real_covered
  rw [union_comm] at he
  exact subset_inter h (isPreconnected_connectedComponentIn.subset_left_of_subset_union
    R.open₁ R.open₀ R.disjoint.symm (h.trans he)
    ⟨p,mem_connectedComponentIn (hm hp),R.M₁_sub hp⟩)

theorem all_components : {C | ∃ p ∈ realLocus R.s, connectedComponentIn (realLocus R.s) p = C} =
    {R.M₀,R.M₁} := by
  ext C
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [R.real_eq] at hp
    exact hp.imp (fun h => R.component₀ h) (fun h => R.component₁ h)
  · have hx : R.M₀.Nonempty := R.first.real_connected.nonempty
    have hy : R.M₁.Nonempty := R.second.real_connected.nonempty
    rintro (rfl|h)
    · exact ⟨_,by rw [R.real_eq]; exact Or.inl hx.choose_spec,R.component₀ hx.choose_spec⟩
    · exact ⟨_,by rw [R.real_eq]; exact Or.inr hy.choose_spec,(R.component₁ hy.choose_spec).trans
        (Set.mem_singleton_iff.mp h).symm⟩

end Realization
end K3HermanRings
end
