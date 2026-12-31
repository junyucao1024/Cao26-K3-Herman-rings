module

public import K3HermanRings.Lattice.Spectrum
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Tactic

/-!
# The full cohomology calculation from push–pull

The projective surfaces provide the intersection matrix. The remark after
Proposition 3.4 additionally uses the dimension of second cohomology and the
two push–pull identities there. We spell out their consequences for every
realization of these data. The proof of entropy is independent of this file.
-/

public noncomputable section

open scoped K3HermanRings.Numerals

namespace K3HermanRings.Lattice

open Penteract Module Polynomial

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  {v : Ax → E} {p : E →ₗ[ℝ] (Ax → ℝ)}

private theorem zero_coeff (hp : ∀ i j, p (v i) j = gram i j)
    {a : Ax → ℝ} (h : p (∑ i, a i • v i) = 0) : ∀ i, a i = 0 := by
  apply gram_kernel
  intro j
  simpa [map_sum,map_smul,Finset.sum_apply,hp] using congrFun h j

private theorem split_space [FiniteDimensional ℝ E] (hp : ∀ i j, p (v i) j = gram i j)
    (hi : LinearIndependent ℝ v) :
    IsCompl (Submodule.span ℝ (Set.range v)) (LinearMap.ker p) := by
  have h₁ : finrank ℝ (Submodule.span ℝ (Set.range v)) = 4 :=
    (finrank_span_eq_card hi).trans (Fintype.card_fin 4)
  have h₂ : finrank ℝ (LinearMap.range p) ≤ 4 := by
    simpa [Ax] using Submodule.finrank_le (LinearMap.range p)
  rw [Submodule.isCompl_iff_disjoint _ _ (by
    rw [h₁,← LinearMap.finrank_range_add_finrank_ker p]
    exact Nat.add_le_add_right h₂ _)]
  apply Submodule.disjoint_def.mpr
  intro x hx hx'
  obtain ⟨a,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  have ha := zero_coeff hp (LinearMap.mem_ker.mp hx')
  simp [ha]

/-- Push–pull for a projection to its two specified factors. -/
def PushPull (v : Ax → E) (p : E →ₗ[ℝ] (Ax → ℝ)) (i j : Ax) (F : End ℝ E) :=
  ∀ x, F x + x = p x j • v i + p x i • v j

private theorem stable {F : End ℝ E} {i j : Ax} (h : PushPull v p i j F) :
    ∀ x ∈ Submodule.span ℝ (Set.range v), F x ∈ Submodule.span ℝ (Set.range v) := by
  intro x hx
  rw [eq_sub_of_add_eq (h x)]
  exact Submodule.sub_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j)))) hx

private theorem coordinates {F : End ℝ E} {i j : Ax} (h : PushPull v p i j F)
    (hi : LinearIndependent ℝ v) (hp : ∀ i j, p (v i) j = gram i j) (l k : Ax) :
    LinearMap.toMatrix (Basis.span hi) (Basis.span hi) (F.restrict (stable h)) l k =
      gram k j * (if i = l then 1 else 0) + gram k i * (if j = l then 1 else 0) -
        (if k = l then 1 else 0) := by
  let b := Basis.span hi
  have he : (F.restrict (stable h) : End ℝ (Submodule.span ℝ (Set.range v))) (b k) =
      gram k j • b i + gram k i • b j - b k := by
    apply Subtype.ext
    simp only [b,LinearMap.restrict_apply,Basis.span_apply,Submodule.coe_sub,
      Submodule.coe_add,Submodule.coe_smul_of_tower]
    rw [← hp,← hp]
    exact eq_sub_of_add_eq (h _)
  rw [LinearMap.toMatrix_apply,he]
  change (b.repr (gram k j • b i + gram k i • b j - b k)) l = _
  simp only [map_sub,map_add,map_smul,Basis.repr_self,sub_apply,add_apply,
    smul_apply,Finsupp.single_apply,smul_eq_mul]
  simp [eq_comm]

/-- Push–pull makes both involutions negate the common annihilator. -/
theorem opposite_on_ker {F : End ℝ E} {i j : Ax} (h : PushPull v p i j F)
    {x : E} (hx : x ∈ LinearMap.ker p) : F x = -x := by
  rw [eq_sub_of_add_eq (h x),LinearMap.mem_ker.mp hx]
  simp

/-- The characteristic polynomial on any real cohomology space with the
K3 dimension and the two double-cover push–pull identities. The normalization
of the four functionals is fixed by the intersection numbers on the surface. -/
theorem full_charpoly [FiniteDimensional ℝ E] {s : Param} (h : Good s)
    (dim : finrank ℝ E = 22)
    (hc : ∀ i j, p (v i) j = numerical h (H s i) (H s j))
    {A B : End ℝ E} (ha : PushPull v p 1 3 A) (hb : PushPull v p 0 2 B) :
    finrank ℝ (LinearMap.ker p) = 18 ∧
    (∀ x ∈ LinearMap.ker p, (A * B) x = x) ∧
    (A * B).charpoly = (X-1)^18 * (X+1)^2 * (X^2-14*X+1) := by
  have hp (i j : Ax) : p (v i) j = gram i j := (hc i j).trans (intersection h i j)
  have hi : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro a he
    exact zero_coeff hp (by rw [he,map_zero])
  let U := Submodule.span ℝ (Set.range v)
  let b := Basis.span hi
  have hs := split_space hp hi
  have hu : finrank ℝ U = 4 := (finrank_span_eq_card hi).trans (Fintype.card_fin 4)
  have hk : finrank ℝ (LinearMap.ker p) = 18 := by
    have had := Submodule.finrank_add_eq_of_isCompl hs
    rw [dim,hu] at had
    omega
  have hid (x : E) (hx : x ∈ LinearMap.ker p) : (A * B) x = x := by
    rw [mul_apply_eq_comp,opposite_on_ker hb hx,map_neg,opposite_on_ker ha hx,neg_neg]
  refine ⟨hk,hid,?_⟩
  have h₁ : ∀ x ∈ U, (A * B) x ∈ U := fun x hx => stable ha _ (stable hb x hx)
  have h₂ : ∀ x ∈ LinearMap.ker p, (A * B) x ∈ LinearMap.ker p := fun x hx => by
    rw [hid x hx]
    exact hx
  have hA : LinearMap.toMatrix b b (A.restrict (stable ha)) = MA := by
    ext i j
    rw [coordinates ha hi hp]
    fin_cases i <;> fin_cases j <;> norm_num [gram,MA]
  have hB : LinearMap.toMatrix b b (B.restrict (stable hb)) = MB := by
    ext i j
    rw [coordinates hb hi hp]
    fin_cases i <;> fin_cases j <;> norm_num [gram,MB]
  have hT : LinearMap.toMatrix b b ((A * B).restrict h₁) = MT := by
    rw [← multiply,← hA,← hB,← LinearMap.toMatrix_mul]
    rfl
  have hK : ((A * B).restrict h₂ : End ℝ (LinearMap.ker p)) = 1 := by
    exact LinearMap.ext fun x => Subtype.ext (hid x x.property)
  rw [LinearMap.charpoly_eq_charpoly_restrict_mul_of_isCompl hs (f := A * B) h₁ h₂,
      hK,LinearMap.charpoly_one,hk,← LinearMap.charpoly_toMatrix _ b,hT,charpoly_T]
  ring

end K3HermanRings.Lattice
end
