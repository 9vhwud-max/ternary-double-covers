import Ternary.AsphodelFuseThird

/-! The missing trit of a marking owner. -/
namespace Ternary.AsphodelBoth
open Cycle Lift
set_option maxHeartbeats 15440000
set_option maxRecDepth 15446

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open AsphodelWitness
open AsphodelFuse
set_option synthInstance.maxSize 4096 in
theorem three_ink {a b c x : Ink} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (xa : x≠a) (xb : x≠b) : x=c := by
  have t : ∀ a b c x : Fin 3, a≠b → a≠c → b≠c → x≠a → x≠b → x=c := by
    decide +kernel
  exact t a b c x ab ac bc xa xb

theorem skip (m : b∈units L v) (p : isPair (axis b i)=1)
    (hx : axis v i=some x) : omission (axis b i)≠x := by
  intro e
  exact avoid m p (by rw [e,hx])

theorem host (s : tick L v i=1) (m : b∈units L v) :
    isPair (axis b i)=1 := live_pair (tick_live s) _ m

end Ternary.AsphodelBoth
