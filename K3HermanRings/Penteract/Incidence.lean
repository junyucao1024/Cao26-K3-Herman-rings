module

public import K3HermanRings.Penteract.Eliminate
import Mathlib.Tactic

/-!
# Two incidence counts for a penteract

A first jet imposes six conditions with five moving coordinates.
A rank singularity imposes four with three moving coordinates.
In both cases the parameter count drops from 32 to 31.
-/

@[expose] public noncomputable section

namespace K3HermanRings.Penteract

open Finset Function MvPolynomial

def flipAt (d : Word) (i : Slot) := update d i (1 - d i)

def jet (d : Word) : Finset Word := insert d (univ.image (flipAt d))

theorem digit_flip (a : Digit) : 1 - a ≠ a := by revert a; decide

theorem jet_card (d : Word) : (jet d).card = 6 := by
  have hi : Injective (flipAt d) := by
    intro i j h
    by_contra hn
    have hh := congrFun h i
    simp only [flipAt, update_self, update_of_ne hn] at hh
    exact digit_flip _ hh
  have hn : d ∉ univ.image (flipAt d) := by
    intro h
    obtain ⟨i,_,he⟩ := mem_image.mp h
    have hh := congrFun he i
    simp only [flipAt, update_self] at hh
    exact digit_flip _ hh
  rw [jet,card_insert_of_notMem hn,card_image_of_injective _ hi]
  simp [Slot]

theorem Critical.in_chart {s : Tensor5 ℂ} (h : Critical s) :
    ∃ d, Incidence d univ (jet d) s := by
  obtain ⟨x,hx,hc⟩ := h
  obtain ⟨d,t,hn⟩ := normalize hx
  refine ⟨d,t,by simp,?_⟩
  intro w hw
  have hi : ∃ i : Slot, ∀ j, j ≠ i → w j = d j := by
    rcases mem_insert.mp hw with he|he
    · exact ⟨0,fun j _ => congrFun he j⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact ⟨i,fun _ hji => update_of_ne hji _ _⟩
  obtain ⟨i,hi⟩ := hi
  apply contract_zero_scale (hc i (chart d t w i))
  intro j
  by_cases hji : j = i
  · subst j
    exact ⟨1,by simp⟩
  · rw [update_of_ne hji]
    simpa only [chart, hi j hji] using hn j

def pairAt (d : Word) (i j : Slot) (b : Digit × Digit) :=
  update (update d i b.1) j b.2

def face (d : Word) (i j : Slot) : Finset Word := univ.image (pairAt d i j)

def fixedSlots (i j : Slot) : Finset Slot := (univ.erase i).erase j

theorem face_card (d : Word) {i j : Slot} (hne : i ≠ j) :
    (face d i j).card = 4 := by
  have hi : Injective (pairAt d i j) := by
    intro x y h
    apply Prod.ext
    · simpa [pairAt,hne] using congrFun h i
    · simpa [pairAt] using congrFun h j
  rw [face,card_image_of_injective _ hi]
  simp [Digit]

theorem fixedSlots_card {i j : Slot} (hne : i ≠ j) : (fixedSlots i j).card = 3 := by
  rw [fixedSlots,card_erase_of_mem (by simp [hne.symm]),card_erase_of_mem (mem_univ i)]
  simp [Slot]

theorem RankZero.in_chart {s : Tensor5 ℂ} (h : RankZero s) :
    ∃ i j, i ≠ j ∧ ∃ d, Incidence d (fixedSlots i j) (face d i j) s := by
  obtain ⟨i,j,hij,x,hx,hc⟩ := h
  obtain ⟨d,t,hn⟩ := normalize hx
  let v : Slot → ℂ := fun l => if l ∈ fixedSlots i j then t l else 0
  refine ⟨i,j,hij,d,v,fun l hl => by simp [v,hl],?_⟩
  intro w hw
  obtain ⟨b,_,rfl⟩ := mem_image.mp hw
  let y := chart d v (pairAt d i j b)
  apply contract_zero_scale (hc (y i) (y j))
  intro l
  by_cases hj : l = j
  · subst l
    exact ⟨1,by simp [y]⟩
  rw [update_of_ne hj]
  by_cases hi : l = i
  · subst l
    exact ⟨1,by simp [y]⟩
  rw [update_of_ne hi]
  have hl : l ∈ fixedSlots i j := by simp [fixedSlots,hi,hj]
  simpa only [chart, v, ite_eq_left_iff, hl, ite_true, pairAt, update_of_ne hj, update_of_ne hi]
    using hn l

end K3HermanRings.Penteract
end
