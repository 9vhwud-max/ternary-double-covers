import Ternary.WhitefaceHalf

/-! A single nonnegative signed half suffices at any position. -/
namespace Ternary.Whiteface
open Lower Chart
set_option maxHeartbeats 5150000
set_option maxRecDepth 5156

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Skylarkfinch
variable {q : Panel d}

open Crimsonchat
open Hawkeagle
open Canopybird
open Graywing
open Whydah
open Quelea
open Nestingbird

theorem bisect (i : Fin d) : Tiling [cut i false,cut i true] := by
  intro m
  have h (t) := (halves i t (plain d) (vacant d) m).1
  simp only [total_cons,h]
  cases axis m i <;> rfl

theorem value (i : Fin d) (t : Bool) (r : Point d) (a : Item d) :
    amount (cut i t) r a = price a * cell (axis r i) (axis a.1 i) t := by
  exact congrArg (price a * ·) (halves i t r a.1 (blank d)).2.1

theorem clean_half (L : List (Item d)) (r : Point d) (i : Fin d) :
    Light (images L (cut i false)) (net L (cut i false) r) := by
  intro c _
  apply zsum_nonneg
  intro a _
  split
  · rw [value]
    have hn (v : Fin 3) (s : Side) : 0 ≤ cell v s false := by
      cases s <;> rename_i x <;> revert x v <;> decide
    have hp : 0 ≤ price a := by unfold price; split <;> decide
    exact Int.mul_nonneg hp (hn _ _)
  exact Int.le_refl _

theorem one_axis (h : Covers L) (hf : Below d) (i : Fin d)
    (hc : Light (images L (cut i true)) (net L (cut i true) r)) :
    2^d ≤ L.length := by
  have aux (q) (hq : q ∈ [cut i false,cut i true]) :
      left q < d ∧ ones q ≤ 1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl <;> exact dim _ _
  have hl := enough hf (P:=[cut i false,cut i true]) (fun q hq => (aux q hq).1)
  apply narrow (r:=r) h (bisect i) hl _ (fun q hq => (aux q hq).2)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact clean_half _ _ _
  exact hc

end Ternary.Whiteface
