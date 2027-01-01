import Ternary.AsphodelPlacesOmit

/-! Index an arrival by a destination, a column and a row. -/
namespace Ternary.AsphodelRemainderPair
open Cycle Lift
set_option maxHeartbeats 16610000
set_option maxRecDepth 16616

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop

open AsphodelWitness AsphodelFuse
open AsphodelLoom
open AsphodelWeft
open AsphodelPulse
open AsphodelEvenness
open AsphodelTrit
open AsphodelBoard AsphodelBoth
open AsphodelLetter
open AsphodelDirection
open AsphodelPosition
open AsphodelPlaces
/-- A selected incidence is indexed by the destination and an ordered
    pair (column, row); no owner is part of the index. -/
structure Rise (L : List (Box d)) (z : Window d) (i k : Fin d) : Prop where
  row : On L z k
  ne : i ≠ k
  letter : axis z i ≠ none
  rest : ¬oddRow L z i
  step : ∀ a : Ink, axis z k≠some a → On L (child z k a) i

theorem Rise.ink (s : Rise L z i k) : ∃ x, axis z i=some x :=
  Option.ne_none_iff_exists'.mp s.letter

theorem Rise.separate (s : Rise L z i k) (p : On L z l) : i ≠ l :=
  fun e => s.rest (e.symm ▸ p.odd)

end Ternary.AsphodelRemainderPair
