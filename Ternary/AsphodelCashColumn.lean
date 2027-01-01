import Ternary.AsphodelTradeBudget

/-! A spare selected column at a dirty triple. -/
namespace Ternary.AsphodelCash
open Cycle Lift
set_option maxHeartbeats 16360000
set_option maxRecDepth 16366

open Lower Chart Plover Heron Pine Auk Brant
open Whiteneck Violetcap Specklewing
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open scoped Classical
open AsphodelLow AsphodelTap AsphodelSignal AsphodelRead
open AsphodelAlignment AsphodelOrigin AsphodelWitness AsphodelFuse
open AsphodelMove Topaza
variable {d : Nat} {L : List (Box d)} {b e : Box d} {v z : Window d}
variable {i j k l : Fin d} {t a : Ink} {R q : Nat}
open AsphodelTrace3
open AsphodelPair
open AsphodelAxis
open Lightwing (pickup pickup_cost)
open AsphodelOuter
open Goosefinch (scratches scratch_bound)
open AsphodelFlow
open AsphodelTotal
open AsphodelDock
open AsphodelCount
open AsphodelDepth
open AsphodelError
open AsphodelZones
open AsphodelPoints
open AsphodelTerms
open AsphodelPending
open AsphodelPull
open AsphodelWindow
open AsphodelTrade
noncomputable def columnPart (L : List (Box d)) (R : Nat) (t : Ink)
    (i j k l : Fin d) (z : Window d) :=
  slot L R (child z k t) j * dirty L i k l z

theorem one_column (L : List (Box d)) (R : Nat) (t : Ink) (i k l : Fin d) :
    sumI (fun j => Brant.tally (columnPart L R t i j k l)) ≤
      R*total3D (dirty L) i k l := by
  rw [←tally_axes (fun z j => columnPart L R t i j k l z),total3D,←tally_mul]
  apply census_mono
  intro z
  simp only [columnPart,axis_mul]
  exact Nat.mul_le_mul_right _ (capR L R (child z k t))

end Ternary.AsphodelCash
