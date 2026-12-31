module

public import K3HermanRings.Intersection.Form
import Mathlib.Tactic

/-!
# The mixed density in changing coordinates

The reciprocal change on the line is exactly offset by its spherical
area factor. The two-dimensional determinant from the source cancels
the transformation factor of the residue.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Intersection

open Set Filter Projective Calculus Residue Penteract
open scoped Topology

variable {s : Param} {U V : Set CPhase} {j k : CPhase → Surface s}
  {x y : CPhase} {r : CPhase → CPhase} {f g : Scalar}

theorem ham_congr (he : f =ᶠ[𝓝 x] g) : ham f x = ham g x := by
  rw [ham,ham,d,d,d,d,he.fderiv_eq]

theorem ham_inv (hf : AnalyticAt ℂ f x) (hn : f x ≠ 0) :
    ham ((fun a => a⁻¹) ∘ f) x = (-(f x ^ 2)⁻¹) • ham f x := by
  have hd := ((hasDerivAt_inv hn).comp_hasFDerivAt x hf.differentiableAt.hasFDerivAt).fderiv
  simp [ham,d,hd,smul_sub,smul_smul]

theorem density_inv {w : ℂ} (hw : w ≠ 0) :
    density w⁻¹ * ‖-(w^2)⁻¹‖^2 = density w := by
  have hn := norm_ne_zero_iff.mpr hw
  simp only [density,norm_inv,norm_neg,norm_pow]
  rw [inv_pow, show 1 + (‖w‖^2)⁻¹ = (1+‖w‖^2) / ‖w‖^2 by field_simp; ring]
  field_simp

theorem expand (L : CPhase →L[ℂ] ℂ) (v : CPhase) : L v = v 0 * L (e 0) + v 1 * L (e 1) := by
  have he : v = v 0 • e 0 + v 1 • e 1 := by
    funext i
    fin_cases i <;> simp [e]
  exact (congrArg L he).trans (by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul])

theorem ham_comp (hf : AnalyticAt ℂ f (r y)) (hr : AnalyticAt ℂ r y) :
    fderiv ℂ r y (ham (f ∘ r) y) =
      (fderiv ℂ r y).det • ham f (r y) := by
  let L := fderiv ℂ r y
  let a := L (e 0)
  let b := L (e 1)
  have h (i : Digit) : d (f ∘ r) i y = L (e i) 0 * d f 0 (r y) + L (e i) 1 * d f 1 (r y) := by
    unfold d
    rw [fderiv_comp _ hf.differentiableAt hr.differentiableAt]
    exact expand _ (L (e i))
  have he : L.det = det a b := det_two L
  change L _ = L.det • _
  rw [ham,ham,map_sub,map_smul,map_smul,he,h,h]
  change (b 0 * _ + b 1 * _) • a - (a 0 * _ + a 1 * _) • b = _
  funext i
  fin_cases i <;> simp [det,e] <;> ring

namespace Form

variable (F : Form s) (G : Pencil s)

def localWeight (F : Form s) (j : CPhase → Surface s) (f : Scalar) (x : CPhase) :=
  density (f x) * F.val j x (ham f x)

def inChart (F : Form s) (G : Pencil s) (j : CPhase → Surface s) (x : CPhase) :=
  F.localWeight j (G.localFun j (G.index j x)) x / ‖omega j x‖^2

theorem independent (hj : Chart U j) (hx : x ∈ U) {i l : Digit}
    (hi : (G (j x)).rep i ≠ 0) (hl : (G (j x)).rep l ≠ 0) :
    F.localWeight j (G.localFun j i) x = F.localWeight j (G.localFun j l) x := by
  by_cases he : i = l
  · rw [he]
  have he₁ : i+1 = l := by revert he; fin_cases i <;> fin_cases l <;> decide
  have he₂ : l+1 = i := by revert he; fin_cases i <;> fin_cases l <;> decide
  have he' : G.localFun j i = (fun a => a⁻¹) ∘ G.localFun j l := by
    funext v
    simp [Pencil.localFun,affine,he₁,he₂]
  have hn : G.localFun j l x ≠ 0 := by
    simpa [Pencil.localFun,affine,he₂] using div_ne_zero hi hl
  rw [he',localWeight,localWeight,Function.comp_apply,
    ham_inv (f := G.localFun j l) (G.hol (hj.analytic _ hx) hl) hn,F.scale hj hx,← mul_assoc,density_inv hn]

theorem chart_eq (hj : Chart U j) (hx : x ∈ U) {i : Digit} (hi : (G (j x)).rep i ≠ 0) :
    F.inChart G j x = F.localWeight j (G.localFun j i) x / ‖omega j x‖^2 := by
  rw [inChart,Pencil.index,F.independent G hj hx (digit_ne (G (j x))) hi]

theorem change (h : Good s) (hj : Chart U j) (hk : Chart V k) (hx : x ∈ U) (hy : y ∈ V)
    (he : k y = j x) : F.inChart G k y = F.inChart G j x := by
  obtain ⟨r,hr,hr',ht⟩ := hj.transition hx (hk.analytic _ hy) he
  subst x
  let i := digit (G (j (r y)))
  have hi : (G (j (r y))).rep i ≠ 0 := digit_ne _
  have hi' : (G (k y)).rep i ≠ 0 := by rw [he]; exact hi
  have ht' : k =ᶠ[𝓝 y] j ∘ r := ht.mono fun _ hw => hw.2.symm
  have hw := pullback h (hj.analytic _ hx) (hk.analytic _ hy) hr rfl ht'
  have hn := right_ne_zero_of_mul (hw ▸ nonvanishing h hk hy :
    omega j (r y) * (fderiv ℂ r y).det ≠ 0)
  have he' : G.localFun k i =ᶠ[𝓝 y] G.localFun j i ∘ r :=
    ht'.mono fun _ hw => congrArg (affine i ∘ G) hw
  rw [F.chart_eq G hk hy hi',F.chart_eq G hj hx hi,localWeight,localWeight,
    F.pull hj hk hx hy hr rfl ht',ham_congr he',ham_comp (f := G.localFun j i) (G.hol (hj.analytic _ hx) hi) hr,
    F.scale hj hx,he'.eq_of_nhds,Function.comp_apply,hw,norm_mul,mul_pow,
    mul_comm (‖(fderiv ℂ r y).det‖^2),← mul_assoc,
    mul_div_mul_right _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))]

end Form
end K3HermanRings.Intersection
end
