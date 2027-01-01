import Ternary.AsphodelWarpCorner

/-! Both original owners reach the missing letter of the row third. -/
namespace Ternary.AsphodelWarp
open Cycle Lift
set_option maxHeartbeats 16640000
set_option maxRecDepth 16646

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
theorem full_mates (g : Upright L) (s : Rise L z i k)
    (cs : ThirdAt L z k C) (a0 : Seats L z b e) :
    b∈units L (child z i (omission (axis C i))) ∧
    e∈units L (child z i (omission (axis C i))) ∧ b≠e := by
  have mb := (in_seats a0).mpr (Or.inl rfl)
  have me := (in_seats a0).mpr (Or.inr rfl)
  obtain ⟨pb,_,bf⟩ := pair_both g s mb cs
  obtain ⟨pe,_,ef⟩ := pair_both g s me cs
  exact ⟨carry_letter mb pb bf,carry_letter me pe ef,
    fun h => apart g s.row a0 (by rw [h])⟩

theorem Corner.misses (r : Corner L z i k D t) : D∉units L z :=
  fun m => avoid m r.side.pair r.tip

end Ternary.AsphodelWarp
