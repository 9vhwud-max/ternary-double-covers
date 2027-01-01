import Ternary.AsphodelForkOnly

/-! A pointwise bound without a factor counting all windows. -/
namespace Ternary.AsphodelShade
open Cycle Lift
set_option maxHeartbeats 15870000
set_option maxRecDepth 15876

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open scoped Classical
open Tigerfinch Topaza AsphodelLow AsphodelTap AsphodelSignal AsphodelRead
open AsphodelAlignment AsphodelOrigin AsphodelSpill
open AsphodelClash (localized)
open AsphodelWitness AsphodelFuse
variable {g : Box d} {m : Fin d} {p q R : Nat}
open AsphodelTrigger
open AsphodelOpen
open AsphodelMarks
open AsphodelPaths
open AsphodelHome
open AsphodelCost
open AsphodelCouple
open AsphodelReverse
open AsphodelFork
theorem at_window (h : Double L) (R q s : Nat) (t : Ink) (z : Window d) :
    108*s^2*incoming L R q t z ≤
      108*d*s^3*countAt L z + 192*q*(loadR L R z)^3 + 162*s*localCost L R q z := by
  by_cases a : countAt L z=2
  · obtain ⟨b,e,hn⟩ := two_slots (show (units L z).length=2 from a)
    have p : Seats L z b e := .inl hn
    have f := Nat.mul_le_mul_left (108*s^2) (split_all h p R q t)
    have g := two_colours h R q s t z b e
    rw [a]
    grind
  rw [vanish h a,Nat.mul_zero]
  exact Nat.zero_le _

end Ternary.AsphodelShade
