import Ternary.GoldbirdConstant

/-! Recovering two labels with multiplicity. -/
namespace Ternary.Finchlet
open Cycle Lift
set_option maxHeartbeats 6790000
set_option maxRecDepth 6796

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing Windhover Dryad Cloudwing Blossomwing Dodo
open Stonebird Goldwing Waterdove Chinwing Plumelet Skyrunner Antwing Pipette Goldbird
variable {d : Nat} {L : List Tile} {b : Tile} {x y : Pt}




theorem by_count {α : Type} [BEq α] [LawfulBEq α] {A B : List α}
    (v : ∀ x, A.count x=B.count x) : A.Perm B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => exact List.Perm.refl _
    | cons b B => have k := v b; simp at k
  | cons a A ih =>
    have p : a∈B := List.count_pos_iff.mp (by rw [←v]; simp)
    have t := List.perm_cons_erase p
    have e : ∀ x, A.count x=(B.erase a).count x := by
      intro x
      have r := (v x).trans (t.count_eq x)
      rw [List.count_cons,List.count_cons] at r
      omega
    exact ((ih e).cons a).trans t.symm

theorem uniform_paint {a : Hue} (q : x.length=d) :
    Uniform a d (paint a x) := by
  refine ⟨by simp [paint,q],?_⟩
  intro s k
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp k
  exact paint_tag _ _

theorem unique_label {a j : Hue} (n : 1≤d) (p : Uniform a d b) (q : Uniform j d b) :
    a=j := by
  cases b with
  | nil =>
    have k := p.1
    simp at k
    omega
  | cons s u => exact (p.2 s (by simp)).symm.trans (q.2 s (by simp))

def copies (a b i : Hue) : Nat := (if i=a then 1 else 0) + (if i=b then 1 else 0)

theorem choose {x y z : Nat} (u : x+y+z=2) :
    ∃ a b : Hue, x=copies a b 0 ∧ y=copies a b 1 ∧ z=copies a b 2 := by
  have m : (x=2 ∧ y=0 ∧ z=0) ∨ (x=0 ∧ y=2 ∧ z=0) ∨
      (x=0 ∧ y=0 ∧ z=2) ∨ (x=1 ∧ y=1 ∧ z=0) ∨
      (x=1 ∧ y=0 ∧ z=1) ∨ (x=0 ∧ y=1 ∧ z=1) := by omega
  rcases m with h|h|h|h|h|h <;> obtain ⟨rfl,rfl,rfl⟩ := h <;> decide

theorem pick_labels (v : Close d L) : ∃ a b : Hue, ∀ i, freq d L i 0 = copies a b i := by
  have t := (ends v).1
  unfold value at t
  rw [uniform_freq v 0 d (Nat.le_refl d)] at t
  obtain ⟨a,b,p,q,r⟩ := choose t
  refine ⟨a,b,?_⟩
  intro i
  rcases hues i with rfl|rfl|rfl
  · exact p
  · exact q
  · exact r

end Ternary.Finchlet
