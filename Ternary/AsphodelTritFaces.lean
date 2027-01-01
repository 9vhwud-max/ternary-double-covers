import Ternary.AsphodelTritRegular

/-! Positive and vacant tests under the line hypotheses. -/
namespace Ternary.AsphodelTrit
open Cycle Lift
set_option maxHeartbeats 16550000
set_option maxRecDepth 16556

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
theorem On.empty (g : Upright L) (p : On L v i) :
    countAt L (put v i none)=0 := (g.face _ _ p.odd).1

theorem On.full (g : Upright L) (p : On L v i) :
    countAt L v=2 := by
  obtain ⟨a,ha⟩ := p.ink
  have e := (g.face _ _ p.odd).2 a
  rwa [child,←ha,put_back] at e

theorem vacant (g : Upright L) (w0 : countAt L w=0) (wj : axis w j≠none) :
    ¬oddRow L w j := fun q => by
  have a := On.full g (v:=w) (i:=j) ⟨wj,q⟩
  omega

end Ternary.AsphodelTrit
