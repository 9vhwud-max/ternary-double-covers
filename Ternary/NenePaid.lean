import Ternary.NeneMinimum

/-! Discard every zero-priced low signal. -/
namespace Ternary.Nene
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow
variable {P : List (Box 3)} {V : List (List (Box 3))}
open Fruitcrow

def paid (U : List (List (Box d))) :=
  U.filter (fun C => decide (save (firstBit C)≠0))

variable {U : List (List (Box d))}

theorem same_signals (U : List (List (Box d))) (w) :
    total (paid U) (fun C => firstBit C w)=total U (fun C => firstBit C w) := by
  induction U with
  | nil => rfl
  | cons C U ih =>
    by_cases k : save (firstBit C)=0
    · have t := presence C w
      have r : paid (C::U)=paid U := by simp [paid,k]
      rw [r,ih,total_cons]
      omega
    have r : paid (C::U)=C::paid U := by simp [paid,k]
    rw [r,total_cons,total_cons,ih]

theorem paid_cost (U : List (List (Box d))) :
    (paid U).length≤Railbird.base U firstBit := by
  induction U with
  | nil => exact Nat.le_refl _
  | cons C U ih =>
    unfold Railbird.base at *
    rw [total_cons]
    by_cases k : save (firstBit C)=0
    · simpa [paid,k] using ih
    have t : paid (C::U)=C::paid U := by simp [paid,k]
    rw [t,List.length_cons];omega

theorem reduced {B : List (Box d)} (h : Filled (U++atoms B)) :
    Filled (paid U++atoms B) := by
  constructor
  · intro C m
    apply h.1
    rcases List.mem_append.mp m with r|r
    · exact List.mem_append_left _ (List.mem_filter.mp r).1
    exact List.mem_append_right _ r
  intro w
  have s := same_signals U w
  have v := h.2 w
  simp only [total,List.map_append,List.sum_append] at s v ⊢
  rw [s];exact v

end Ternary.Nene
