import Ternary.NighthawkStart

/-! A general clipped test and the first two applications to mixed covers. -/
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

theorem accounting {r : Nat} {V : List (List (Box (3+r)))} {M : List (Box (3+r))}
    (h : Mixed V.flatten M) (e : Solid V) (p : ∀ C∈V, Panel C) :
    2^(3+r)+groups V ≤ V.flatten.length+M.length+debt V r 0 bit := by
  obtain ⟨k,v⟩ := actual h e p
  have w := clipped (show Ready 0 V bit from
    ⟨start_good k,fun _ => k,fun _ => start_clean k⟩) v
  have := Nighthawk.refund h e p
  omega

theorem arbitrary_star {V : List (List (Box 4))} {M : List (Box 4)}
    (h : Mixed V.flatten M) (e : Solid V) (p : ∀ C∈V, Panel C) :
    8≤Railbird.base V (lower bit none)+(crop none M).length := by
  obtain ⟨k,v⟩ := actual h e p
  exact first_three k v none

theorem four_axes {V : List (List (Box 4))} {M : List (Box 4)}
    (h : Mixed V.flatten M) (e : Solid V) (p : ∀ C∈V, Panel C) :
    16+groups V≤V.flatten.length+M.length := by
  obtain ⟨k,v⟩ := actual h e p
  have := four k v
  have := Nighthawk.refund h e p;omega

theorem five_axes {V : List (List (Box 5))} {M : List (Box 5)}
    (h : Mixed V.flatten M) (e : Solid V) (p : ∀ C∈V, Panel C) :
    127+4*groups V≤4*(V.flatten.length+M.length)+hits V (lower bit none) := by
  obtain ⟨k,v⟩ := actual h e p
  have := five k v
  have := Nighthawk.refund h e p;omega

end Ternary.Nighthawk
