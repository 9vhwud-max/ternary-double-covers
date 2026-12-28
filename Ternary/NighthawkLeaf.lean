import Ternary.NighthawkPartition

/-! Seven unconditionally, eight after at most one star. -/
namespace Ternary.Nighthawk
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
variable {α : Type} {S : List α} {f : α → Signal d}
  {g : α → Signal (d+1)} {V : List (List (Box d))}

variable {u : α → Signal 3} {B : List (Box 3)}

theorem bare (h : Good S u) (e : Covered S u B) :
    7≤Railbird.base S u+B.length := by
  obtain ⟨H,W,p,q,k,l,m⟩ := partition h
  rw [k]
  exact low_floor p q (fun w => by rw [←l];exact e w)

theorem safe (h : Good S u) (e : Covered S u B) (s : Clean S u) :
    8≤Railbird.base S u+B.length := by
  obtain ⟨H,W,p,q,k,l,m⟩ := partition h
  rw [k]
  apply price p q (fun w => by rw [←l];exact e w)
  intro a b c
  exact Nat.le_trans (Nat.le_of_eq (m (Nene.here (d:=3) (a,b,c,()))).symm) (s (a,b,c,()))

theorem start_three (h : Start S u) (e : Covered S u B) :
    8≤Railbird.base S u+B.length := safe (start_good h) e (start_clean h)

theorem first_three {u : α → Signal 4} {B : List (Box 4)}
    (h : Start S u) (e : Covered S u B) (x : Cut) :
    8≤Railbird.base S (lower u x)+(crop x B).length := by
  cases x with
  | some v => exact start_three (start_letter h v) (branch_cover e _)
  | none => exact safe (branch_good (start_good h) _) (branch_cover e _) (star_clean h)

end Ternary.Nighthawk
