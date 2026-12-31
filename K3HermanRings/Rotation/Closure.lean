module

public import K3HermanRings.Rotation.Weierstrass
public import K3HermanRings.Dynamics.Orbits
import Mathlib.Tactic

/-!
# The compact closure of the iterates with their rotation parameters

The ambient product has the topology of pointwise convergence.
Composition need only be continuous on the right. On the left the
argument first composes with an actual iterate.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Rotation

open Filter Set Function
open scoped Topology

variable {X : Type} [MetricSpace X] {T : X ≃ₜ X} {a b c : TwoTorus} {f g : X → X} {x : X}

def powers (T : X ≃ₜ X) (a : TwoTorus) (n : ℤ) : TwoTorus × (X → X) :=
  (n • a,⇑(T^n))

def space (T : X ≃ₜ X) (a : TwoTorus) := closure (range (powers T a))

def Limit (T : X ≃ₜ X) (a b : TwoTorus) (f : X → X) := (b,f) ∈ space T a

theorem member (T : X ≃ₜ X) (a : TwoTorus) (n : ℤ) : Limit T a (n • a) ⇑(T^n) :=
  subset_closure (mem_range_self (f := powers T a) n)

theorem neutral (T : X ≃ₜ X) (a : TwoTorus) : Limit T a 0 id := by
  simpa using! member T a 0

theorem Limit.filter (hf : Limit T a b f) :
    ∃ l : Filter ℤ, l.NeBot ∧ Tendsto (fun n : ℤ => n • a) l (𝓝 b) ∧
      Tendsto (fun n : ℤ => ⇑(T^n)) l (𝓝 f) := by
  let l := comap (powers T a) (𝓝 (b,f))
  have hn : l.NeBot := comap_neBot_iff_frequently.mpr (mem_closure_iff_frequently.mp hf)
  have ht : Tendsto (powers T a) l (𝓝 (b,f)) := tendsto_comap
  exact ⟨l,hn,ht.fst_nhds,ht.snd_nhds⟩

theorem Limit.shift (hf : Limit T a b f) (n : ℤ) :
    Limit T a (n • a + b) (⇑(T^n) ∘ f) := by
  let L : TwoTorus × (X → X) → TwoTorus × (X → X) :=
    fun p => (n • a + p.1,⇑(T^n) ∘ p.2)
  have hc : Continuous L := by
    unfold L
    exact (continuous_const.add continuous_fst).prodMk (continuous_pi fun x =>
      (T^n).continuous.comp ((continuous_apply x).comp continuous_snd))
  have hm : MapsTo L (range (powers T a)) (range (powers T a)) := by
    rintro _ ⟨m,rfl⟩
    exact ⟨n+m,by rw [powers,add_smul,zpow_add]; rfl⟩
  exact hm.closure hc hf

theorem Limit.comp (hf : Limit T a b f) (hg : Limit T a c g) :
    Limit T a (b+c) (f ∘ g) := by
  let R : TwoTorus × (X → X) → TwoTorus × (X → X) :=
    fun p => (p.1 + c,p.2 ∘ g)
  have hc : Continuous R :=
    (continuous_fst.add continuous_const).prodMk (continuous_pi fun x =>
      (continuous_apply (g x)).comp continuous_snd)
  have hm : MapsTo R (range (powers T a)) (space T a) := by
    rintro _ ⟨n,rfl⟩
    exact hg.shift n
  have h' : MapsTo R (space T a) (space T a) := by
    simpa only [space,closure_closure] using hm.closure hc
  exact h' hf

theorem Limit.pointwise (hf : Limit T a b f) :
    f ∈ closure (range (fun n : ℤ => ⇑(T^n))) := by
  obtain ⟨l,hl,_,ht⟩ := hf.filter
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => mem_range_self n)

theorem family_equi {ι : Type} {F : ι → X → X}
    (hx : x ∈ fatou T) (h : ∀ i, ∃ b, Limit T a b (F i)) :
    EquicontinuousAt F x := by
  have he := equicontinuousAt_iff_range.mp (interior_subset hx :
    EquicontinuousAt (fun n : ℤ => ⇑(T^n)) x)
  apply equicontinuousAt_iff_range.mpr
  apply he.closure.mono
  rintro _ ⟨i,rfl⟩
  obtain ⟨_,hi⟩ := h i
  exact hi.pointwise

theorem joint {ι : Type} {l : Filter ι} {F : ι → X → X} {y : X}
    (he : EquicontinuousAt F x) (ht : Tendsto (fun i => F i x) l (𝓝 y)) :
    Tendsto (uncurry F) (l ×ˢ 𝓝 x) (𝓝 y) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [tendsto_fst.eventually (Metric.tendsto_nhds.mp ht _ (half_pos hε)),
    tendsto_snd.eventually (Metric.equicontinuousAt_iff_right.mp he _ (half_pos hε))]
      with p hp hp'
  exact lt_of_le_of_lt (dist_triangle _ (F p.1 x) _) (by
    rw [dist_comm (uncurry F p)]
    exact add_halves ε ▸ add_lt_add (hp' p.1) hp)

theorem Limit.cont (hf : Limit T a b f) (hx : x ∈ fatou T) : ContinuousAt f x := by
  obtain ⟨l,hl,_,ht⟩ := hf.filter
  exact ht.continuousAt_of_equicontinuousAt (interior_subset hx)

theorem locally_uniform {l : Filter ℤ} [l.NeBot] (ht : Tendsto (fun n : ℤ => ⇑(T^n)) l (𝓝 f)) :
    TendstoLocallyUniformlyOn (fun n : ℤ => ⇑(T^n)) f l (fatou T) :=
  jointly_uniform (fatou_open _) (fun _ hx => ht.continuousAt_of_equicontinuousAt (interior_subset hx))
    (fun x hx => joint (interior_subset hx) (tendsto_pi_nhds.mp ht x))

theorem space_compact [CompactSpace X] (T : X ≃ₜ X) (a : TwoTorus) : IsCompact (space T a) :=
  isClosed_closure.isCompact

theorem projection [CompactSpace X] {γ : ℝ} {v : Phase} (T : X ≃ₜ X)
    (ha : DC γ v) (hg : 0 < γ) (b : TwoTorus) : ∃ f, Limit T (tor v) b f := by
  let S := space T (tor v)
  have hh : IsClosed (Prod.fst '' S) := ((space_compact T _).image continuous_fst).isClosed
  have hs : range (fun n : ℕ => (n:ℤ) • tor v) ⊆ Prod.fst '' S := by
    rintro _ ⟨n,rfl⟩
    exact ⟨_,member T (tor v) n,rfl⟩
  have hb := closure_minimal hs hh (ha.dense hg b)
  obtain ⟨⟨c,f⟩,hcf,hcb⟩ := hb
  change c = b at hcb
  subst c
  exact ⟨f,hcf⟩

end K3HermanRings.Rotation
end
