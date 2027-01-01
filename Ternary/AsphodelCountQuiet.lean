import Ternary.AsphodelDockThird

/-! A zero bill gives two quiet sources. -/
namespace Ternary.AsphodelCount
open Cycle Lift
set_option maxHeartbeats 16260000
set_option maxRecDepth 16266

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
noncomputable def debitAt (L : List (Box d)) (R : Nat) (t : Ink) (z : Window d)
    (i j k l : Fin d) :=
  let v := child z k t
  toll L R z i j k l + slot L R v i * slot L R v j * blemish L k l z +
    slot L R v j * dirty L i k l z + slot L R v i * dirty L j k l z

theorem at_zero (x : LinkTwo L R z t i j k) (y : LinkTwo L R z t i j l)
    (a : debitAt L R t z i j k l=0) : Quiet L z i j k l t t := by
  have p := both_paths (slot_data (show 0<slot L R (child z k t) i by rw [x.left];decide)).2.2
    (slot_data (show 0<slot L R (child z l t) i by rw [y.left];decide)).2.2 x.line y.line j
  simp only [debitAt,x.left,x.right,Nat.one_mul,toll] at a
  exact ⟨by omega,by omega,by omega,by omega⟩

end Ternary.AsphodelCount
