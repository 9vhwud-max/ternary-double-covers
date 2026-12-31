import Ternary.MaskBridgeCarry

/-! The singleton activation also persists on its mask. -/
namespace Ternary.MaskBridge
open Cycle Lift
set_option maxHeartbeats 9140000
set_option maxRecDepth 9146

open Marshjay
open Larkjay (put same)
open Rustywing (Hue)
open Rainjay (alt away observe)
open Reedjay (sample)
open Snowjay (word form input)
open Waterjay (coord)
open MaskSource (mask)
open MaskPower (Wide)
variable {d : Nat}
open MaskWeight (gather)
open MaskShare (contact test flip edge turn still twice fixed)
open MaskFlow (base apex only)
open MaskQuery (spans stays crosses)
open MaskProbe (debt fee invoice burden)
open MaskRule (tip row)
open TagLift (bonus)
open MaskEdge (Low credit quiet lowCount blank cost)
open MaskCriterion (Single)
theorem switch {e : Colors d} {c : Box d} {y z : Bits d} {i : Fin d}
    (q : 0<only e y i c) (v : SameOutside (mask e c) y z) :
    only e z i c=1 := by
  have m := MaskFlow.single q
  have n := (MaskCriterion.separate q).1
  have off (w : Bits d) : base e w c=0 :=
    (MaskShare.bit _ _).resolve_right fun t => n ⟨w,t⟩
  rw [only,ite_eq_left (And.intro (off z) (off (flip i z)))]
  apply (test _ _).mpr
  intro j
  by_cases h : j=i
  · subst j
    simp [edge,Larkjay.self,m,Side.hit]
  have u := (MaskEcho.paid q).2
  have w := (test _ _).mp u j
  cases k : mask e c j
  · simpa only [edge,Larkjay.other _ _ h,sample,v j k] using w
  have g : edge e y i j≠e j := by
    simp [edge,Larkjay.other _ _ h,sample,away]
  have p := MaskLink.avoid (e:=e) u j g (of_decide_eq_true k)
  simp [p,edge,Larkjay.other _ _ h,sample,Side.hit,away]

end Ternary.MaskBridge
