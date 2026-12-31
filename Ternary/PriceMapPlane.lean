import Ternary.PriceEndClean

/-! Record the two-dimensional incidence constraints at a crossing. -/
namespace Ternary.PriceMap
open Cycle Lift
set_option maxHeartbeats 8660000
set_option maxRecDepth 8666

open Rustywing (Hue)
open Marshjay (Colors Bits)
open Larkjay
open Rainjay (observe see_edit)
open Bronzejay (Six Atlas)
open TagProjection
open PriceTerm (live Drop)
open PriceEnd (Clean)
variable {d : Nat}
abbrev Plane := Hue → Hue → Six → Nat

structure Cross (F : Plane) (u v : Six → Hue) (a b : Hue) (s t : Six) : Prop where
  ne : s≠t
  sum : ∀ x y, sum6 (F x y)=2
  first : 0<F a b s
  second : 0<F a b t
  uniqueU : ∀ w, w≠s → u w≠u s
  uniqueV : ∀ w, w≠t → v w≠v t
  row : ∀ x y, y=b ∨ y=v t → Clean u x (F x y)
  col : ∀ x y, x=a ∨ x=u s → Clean v y (F x y)
  editU : ∀ w y x z, x≠u w → z≠u w → F x y w=F z y w
  editV : ∀ w x y z, y≠v w → z≠v w → F x y w=F x z w

def grid (W : Atlas d) (g : Tables d) (i j : Fin d) (x : Colors d) : Plane :=
  fun a b => live W g (put (put x j b) i a)

theorem unchanged (W : Atlas d) (g : Tables d) (x : Colors d)
    (i : Fin d) (s : Six) {a b : Hue} (e : a≠W s i) (m : b≠W s i) :
    live W g (put x i a) s=live W g (put x i b) s := by
  simp only [live,see_edit,e,m,decide_false]

end Ternary.PriceMap
