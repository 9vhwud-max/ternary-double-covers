import Ternary.AsphodelSpillGlobal

/-! Zero exceptional cost makes a pair usable. -/
namespace Ternary.AsphodelTrigger
open Cycle Lift
set_option maxHeartbeats 15780000
set_option maxRecDepth 15786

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
structure Safe (L : List (Box d)) (R q : Nat) (z : Window d) (i k l : Fin d) : Prop where
  light : blemish L k l z=0
  dry : dirty L i k l z=0
  thin : strain L R i k l z ≤ q

theorem safe_of_zero (e : exceptionCost L R q i k l z=0) : Safe L R q z i k l := by
  unfold exceptionCost pairCost AsphodelLock.high at e
  refine ⟨by omega,by omega,?_⟩
  apply Nat.le_of_not_gt
  intro he
  rw [yes he] at e
  omega

end Ternary.AsphodelTrigger
