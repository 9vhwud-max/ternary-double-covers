import Ternary.TagCountingRealize

/-! Realize the Boolean cube sum by substitution in three variables. -/
namespace Ternary.TagFormula
open Cycle Lift
set_option maxHeartbeats 7920000
set_option maxRecDepth 7926

open Rustywing (Hue)
open Marshjay
open Larkjay
open Fernjay (bend slope Flat)
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Bronzejay (Six Atlas)
open Snowjay (word)
variable {d : Nat}
open TagProjection
open TagBlock (Link)
open TagExterior (Square value plane)
open TagGap (DoubleCell)
open TagSymmetry (opposite paired Solo Exclusive)
open TagRelation (Moves Shape)
open TagChoice (third read3 signs determined)
open TagRank (Locked)
open TagHeavy (active_point four_plus extra)
open TagMap (Triple)
open Sandjay (along)
open TagInduction (cube scale floor_one base weight cube_pay square_pay)
open TagCritical (Apart move2)
open TagFamily (Pinned)
/-- First bit to the outermost sum, last bit to the innermost. -/
def fill {α : Type} (i j l : Fin d) (x : Fin d → α) (y : Fin 3 → α) :=
  put (put (put x l (y 0)) j (y 1)) i (y 2)

def subset (i j l : Fin d) (w : Colors d) : Colors 3 :=
  fun k => if k=0 then w l else if k=1 then w j else w i

theorem match3 (i j l : Fin d) (w x : Colors d) (y : Colors 3) :
    fill i j l (observe w x) (observe (subset i j l w) y)=
      observe w (fill i j l x y) := by
  simp only [fill,see_edit]
  rfl

theorem size (f : Bits d → Nat) (i j l : Fin d) (x : Bits d) :
    area (n:=3) (fun y => f (fill i j l x y))=cube f i j l x := by
  change ((f (put (put (put x l false) j false) i false)+
    f (put (put (put x l false) j false) i true))+
    (f (put (put (put x l false) j true) i false)+
    f (put (put (put x l false) j true) i true)))+
    ((f (put (put (put x l true) j false) i false)+
    f (put (put (put x l true) j false) i true))+
    (f (put (put (put x l true) j true) i false)+
    f (put (put (put x l true) j true) i true)))=_
  unfold cube along
  omega

end Ternary.TagFormula
