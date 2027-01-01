import Ternary.AsphodelFansMass

/-! The bound for a fixed source letter. -/
namespace Ternary.AsphodelFans
open Cycle Lift
set_option maxHeartbeats 15880000
set_option maxRecDepth 15886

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
open AsphodelShade
noncomputable def paid (L : List (Box d)) (R q : Nat) (t : Ink) :=
  Brant.tally (incoming L R q t)

theorem one_letter (h : Double L) (R q s : Nat) (t : Ink) :
    108*s^2*paid L R q t ≤
      108*d*s^3*mass L + 192*q*(R*energyR L R) + 162*s*priceAll L R q := by
  have a := census_mono 1 1 (at_window h R q s t)
  have e := census_mono 1 1 (cubic_to_square L R)
  simp only [census_add,census_mul] at a e
  rw [←from_windows]
  unfold paid energyR Brant.mass Brant.tally
  exact Nat.le_trans a (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ e)) (Nat.le_refl _))

end Ternary.AsphodelFans
