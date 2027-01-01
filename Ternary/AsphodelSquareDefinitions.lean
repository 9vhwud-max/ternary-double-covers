import Ternary.AsphodelSplitRows

/-! Corners on the two changing directions. -/
namespace Ternary.AsphodelSquare
open Cycle Lift
set_option maxHeartbeats 15470000
set_option maxRecDepth 15476

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open AsphodelWitness
open AsphodelFuse
open AsphodelBoth
variable {g : Box d} {m n p q : Ink}
open AsphodelOther
open AsphodelSplit
def cross (z : Window d) (k l : Fin d) (t u : Ink) :=
  child (child z k t) l u

theorem cross_rev (kl : k≠l) : cross z k l t u=cross z l k u t :=
  put_comm z k l _ _ kl

def site (z : Window d) (i j k l : Fin d) (a y t u : Ink) :=
  cross (Moorhen.square z i j a y) k l t u

theorem site_rev (kl : k≠l) : site z i j k l a y t u=site z i j l k a y u t :=
  cross_rev kl

end Ternary.AsphodelSquare
