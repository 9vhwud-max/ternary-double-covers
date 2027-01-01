import Ternary.AsphodelReverseBridge

/-! An uncoloured entry is covered by the two owner classes. -/
namespace Ternary.AsphodelReverse
open Cycle Lift
set_option maxHeartbeats 15850000
set_option maxRecDepth 15856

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
noncomputable def arrival (L : List (Box d)) (R q : Nat) (t : Ink)
    (z : Window d) (i k : Fin d) :=
  test (Chosen L R q t z i k)

theorem split_mark (h : Double L) (p : Seats L z b e) (R q : Nat) (t : Ink) (i k : Fin d) :
    arrival L R q t z i k ≤ marked L R q t z b i k + marked L R q t z e i k := by
  unfold arrival
  by_cases a : Chosen L R q t z i k
  · rw [yes a]
    obtain ⟨g,hg⟩ := found h a
    rcases (in_seats p).mp hg.here with rfl|rfl <;> rw [if_present hg] <;> omega
  rw [no a]
  exact Nat.zero_le _

end Ternary.AsphodelReverse
