module

public import K3HermanRings.Penteract.Relabel
public import K3HermanRings.Cover.Exchange
import Mathlib.Tactic

/-!
# Excluding the three possible common divisors

A common vertical or horizontal line would give a zero contraction
with respect to one coordinate and the equation slot. Proportional
equations would give one with respect to both moving coordinates.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Cover

open Model Projective Function

def pencil (s : Param) (y : VPair) : System := fun x z => eqns s ![x,z] y

theorem pencil_apply (s : Param) (y : VPair) (w : VPair) :
    pencil s y (w 0) (w 1) = eqns s w y := rfl

theorem pencil_bilinear (s : Param) (y : VPair) : Bilinear (pencil s y) := by
  constructor
  · intro a b x u z
    funext i
    simp only [pencil,eqns_formula,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Matrix.cons_val_zero,Matrix.cons_val_one,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · intro a b x z v
    funext i
    simp only [pencil,eqns_formula,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Matrix.cons_val_zero,Matrix.cons_val_one,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem proper_five {x y z w e : Vec} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hw : w ≠ 0) (he : e ≠ 0) : Penteract.Proper ![x,y,z,w,e] := by
  intro i
  fin_cases i <;> first | exact hx | exact hy | exact hz | exact hw | exact he

theorem basis_ne (i : Digit) : (basis i : Vec) ≠ 0 := by
  intro he
  simpa using congrFun he i

variable {s : Param} {y : VPair}

theorem pencil_proper (h : Penteract.Good s) (hy : Valid y) : Proper (pencil s y) := by
  have hn := basis_ne 0
  refine ⟨pencil_bilinear s y,?_,?_,?_⟩
  · intro x hx
    by_contra! he
    apply h.2
    refine ⟨2,4,by decide,_,proper_five hx (hy 0) hn (hy 1) hn,?_⟩
    intro z e
    have hh : update (update ![x,y 0,basis 0,y 1,basis 0] 2 z) 4 e = ![x,y 0,z,y 1,e] := by
      funext i; fin_cases i <;> rfl
    rw [hh]
    exact (meets_iff _ _ _ _ _).mp (he z) e
  · intro z hz
    by_contra! he
    apply h.2
    refine ⟨0,4,by decide,_,proper_five hn (hy 0) hz (hy 1) hn,?_⟩
    intro x e
    have hh : update (update ![basis 0,y 0,z,y 1,basis 0] 0 x) 4 e = ![x,y 0,z,y 1,e] := by
      funext i; fin_cases i <;> rfl
    rw [hh]
    exact (meets_iff _ _ _ _ _).mp (he x) e
  · intro t ht
    by_contra! he
    let e : Vec := ![-t 1,t 0]
    have he' : e ≠ 0 := by
      intro hzero
      have h₀ : -t 1 = 0 := congrFun hzero 0
      have h₁ : t 0 = 0 := congrFun hzero 1
      exact ht (funext (Fin.forall_fin_two.mpr ⟨h₁,neg_eq_zero.mp h₀⟩))
    apply h.2
    refine ⟨0,2,by decide,_,proper_five hn (hy 0) hn (hy 1) he',?_⟩
    intro x z
    have hh : update (update ![basis 0,y 0,basis 0,y 1,e] 0 x) 2 z = ![x,y 0,z,y 1,e] := by
      funext i; fin_cases i <;> rfl
    rw [hh]
    change form _ _ _ _ _ _ = 0
    rw [form_coordinates]
    change pencil s y x z 0 * (-t 1) + pencil s y x z 1 * t 0 = 0
    rw [← he x z]
    unfold det
    ring

theorem projection_iff (s : Param) {u : PPair} (hy : Valid y) :
    (u,proj y) ∈ locus s ↔ u ∈ Fiber (pencil s y) := by
  have he := locus_iff s (valid_rep u) hy
  rw [proj_rep] at he
  exact he

theorem projection_rep (s : Param) (p : Ambient) :
    p ∈ locus s ↔ p.1 ∈ Fiber (pencil s (rep p.2)) := Iff.rfl

end K3HermanRings.Cover
end
