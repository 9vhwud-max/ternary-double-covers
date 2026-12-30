import Ternary.ThrushletCertificate
import Ternary.RollerSharp

/-! Two equal-cost descriptions of the central support, after one unit of credit. -/
namespace Ternary.Sootywing
open Lower Chart
set_option maxHeartbeats 6120000
set_option maxRecDepth 6126

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open Ravenhawk Fairyfly Bandbird Hihi Monarchfly Goldenthroat Pinkwing Silveryeye Russetwing
open Silvercap Blackspur Sharpwing Rockpigeon Paintedwing Rufftail
open scoped Classical
variable {d k j r : Nat} {e f : Sheet d} {A D M : List (Box d)} {V W : List (List (Box d))}
  {Z Y : List (Sheet d)} {w : Window d} {b : Box d} {x : Point d} {mode : Bool}

def core6 : List (Box 4) :=
  [(.omitOne 0,.omitOne 2,.omitOne 0,.omitOne 1,()),
   (.omitOne 1,.omitOne 0,.omitOne 0,.omitOne 1,()),
   (.omitOne 2,.omitOne 0,.omitOne 0,.omitOne 1,()),
   (.omitOne 0,.omitOne 1,.omitOne 0,.omitOne 2,()),
   (.omitOne 0,.omitOne 1,.omitOne 1,.omitOne 0,()),
   (.omitOne 0,.omitOne 1,.omitOne 2,.omitOne 0,())]

def core5 : List (Box 4) :=
  [(.one 0,.omitOne 0,.omitOne 0,.omitOne 1,()),
   (.omitOne 0,.one 1,.omitOne 0,.omitOne 1,()),
   (.omitOne 0,.omitOne 1,.omitOne 0,.one 0,()),
   (.omitOne 0,.omitOne 1,.one 2,.omitOne 0,()),
   (.omitOne 0,.omitOne 1,.omitOne 2,.omitOne 0,())]

def west : List (Box 4) :=
  [(.omitOne 0,.omitOne 1,.one 0,.one 0,()),
   (.omitOne 0,.omitOne 2,.one 0,.one 0,()),
   (.omitOne 1,.omitOne 0,.one 0,.one 0,()),
   (.omitOne 2,.omitOne 0,.one 0,.one 0,())]

def east : List (Box 4) :=
  [(.one 0,.one 0,.omitOne 0,.omitOne 1,()),
   (.one 0,.one 0,.omitOne 0,.omitOne 2,()),
   (.one 0,.one 0,.omitOne 1,.omitOne 0,()),
   (.one 0,.one 0,.omitOne 2,.omitOne 0,())]

def plainW : List (Box 4) :=
  [(.one 0,.omitOne 0,.one 0,.one 0,()),
   (.omitOne 0,.one 0,.one 0,.one 0,()),
   (.omitOne 0,.omitOne 0,.one 0,.one 0,())]

def plainE : List (Box 4) :=
  [(.one 0,.one 0,.one 0,.omitOne 0,()),
   (.one 0,.one 0,.omitOne 0,.one 0,()),
   (.one 0,.one 0,.omitOne 0,.omitOne 0,())]

def rest5 : List (Box 4) :=
  [(.one 0,.one 0,.one 0,.one 0,()),
   (.one 0,.omitOne 0,.one 0,.omitOne 0,()),
   (.one 0,.omitOne 0,.omitOne 0,.one 1,()),
   (.omitOne 0,.one 1,.one 0,.omitOne 0,()),
   (.omitOne 0,.one 1,.omitOne 0,.one 1,())]

def arm (mode : Bool) := if mode then east else west
def back (mode : Bool) := (if mode then plainW else plainE) ++ rest5

theorem core_value (x : Point 4) : tally core6 x=2*tally core5 x := by
  obtain ⟨a,b,c,d,⟨⟩⟩ := x
  revert a b c d
  decide +kernel

theorem wing_value (mode : Bool) (x : Point 4) :
    tally (arm mode) x+2*tally (back mode) x+2*tally core5 x=2 := by
  obtain ⟨a,b,c,d,⟨⟩⟩ := x
  revert mode a b c d
  decide +kernel

end Ternary.Sootywing
