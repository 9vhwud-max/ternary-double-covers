import Ternary.AsphodelTriggerChosen

/-! Pay for two rays retaining the same physical owner. -/
namespace Ternary.AsphodelOpen
open Cycle Lift
set_option maxHeartbeats 15790000
set_option maxRecDepth 15796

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
structure SameOwner (L : List (Box d)) (R q : Nat) (t : Ink) (z : Window d)
    (b : Box d) (i k : Fin d) : Prop extends Chosen L R q t z i k where
  here : b∈units L z
  there : b∈units L (child z k t)

structure Common (L : List (Box d)) (R q : Nat) (t : Ink) (z : Window d)
    (b : Box d) (k l m i : Fin d) : Prop where
  first : SameOwner L R q t z b i k
  second : SameOwner L R q t z b i l
  third : SameOwner L R q t z b i m
  kl : Safe L R q z i k l
  km : Safe L R q z i k m
  lm : Safe L R q z i l m

theorem bought (x : SameOwner L R q t z b i k) (y : SameOwner L R q t z b i l)
    (j : Fin d) : AsphodelMove.strike L z i j k l t t ≤ toll L R z i j k l :=
  both_paths x.opening y.opening x.moving y.moving j

end Ternary.AsphodelOpen
