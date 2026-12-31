import Ternary.TagFormulaSlice

/-! Restricting an exact table produces a local bill of at least eleven. -/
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
def costs (g : Tables d) (i j l : Fin d) : Tables d := fun s => cube (g s) i j l

theorem whole (g : Tables d) (i j l : Fin d) :
    bill (costs g i j l)=8*bill g := by
  simp only [bill,costs,scale,sum_mul]

theorem local_bill {W : Atlas d} {g : Tables d} (h : Exact W g)
    (i j l : Fin d) (x : Colors d) :
    11≤sum6 (fun s => costs g i j l s (observe (W s) x)) := by
  let V : Atlas 3 := fun s => subset i j l (W s)
  let f : Tables 3 := fun s y => g s (fill i j l (observe (W s) x) y)
  have a : Exact V f := by
    intro y
    simp only [V,f,match3]
    exact h _
  have z := TagCounting.eleven V f a
  simpa only [bill,f,size,costs] using z

end Ternary.TagFormula
