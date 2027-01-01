import Ternary.AsphodelLinkStrip

/-! A strip from the row third. -/
namespace Ternary.AsphodelLink
open Cycle Lift
set_option maxHeartbeats 16690000
set_option maxRecDepth 16696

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
open AsphodelRemainderPair
open AsphodelThread AsphodelChoice
variable {B C D E F : Box d}
open AsphodelWarp
open AsphodelTrap
open AsphodelLedge AsphodelSquare AsphodelSplit
open AsphodelKey
open AsphodelMate
theorem core_strip (g : Upright L) (si : Rise L z i k)
    (sj : Rise L z j k) (c0 : ThirdAt L z k C)
    (mb : b∈units L z) :
    Strip L z i j k (omission (axis b i)) C := by
  obtain ⟨_,pi,cb⟩ := pair_both g si mb c0
  obtain ⟨_,pj,_⟩ := pair_both g sj mb c0
  refine ⟨c0.tip,?_,fun t _ ht hy => across (c0.away _ ht) pi pj cb.symm hy⟩
  intro l p kl
  exact ⟨transverse_pair g si.row p kl c0,fun h => transverse_omit g si.row p kl c0 h rfl⟩

end Ternary.AsphodelLink
