import Ternary.PriceOffsetVacant

/-! Three slots have the alternative tag. -/
namespace Ternary.PriceOffset
open Cycle Lift
set_option maxHeartbeats 8680000
set_option maxRecDepth 8686

open Rustywing (Hue)
open Marshjay (Colors Bits)
open Larkjay
open Rainjay (observe see_edit)
open Bronzejay (Six Atlas)
open TagProjection
open PriceTerm (live Drop)
open PriceEnd (Clean)
variable {d : Nat}
open PriceMap (Plane Cross)
open PriceAffine (colors alternative transpose two_only pick)
def Rich (u : Six → Hue) (z : Hue) :=
  ∃ r t w : Six, r≠t ∧ r≠w ∧ t≠w ∧ u r=z ∧ u t=z ∧ u w=z

theorem rich {F : Plane} {u v : Six → Hue} {a b : Hue} {s t : Six}
    (c : Cross F u v a b s t) : Rich u (u t) := by
  obtain ⟨r,_,e,f⟩ := alternative c
  obtain ⟨w,p⟩ := pick _ (c.sum (u t) (v s))
  have l := forced c p
  have m : v w=v s := forced (transpose c) p
  have x := (c.col a b (.inl rfl)).off t c.second
  have y := (c.col a b (.inl rfl)).off s c.first
  have h := c.uniqueV s c.ne
  exact ⟨r,t,w,by grind,by grind,by grind,e,rfl,l⟩

end Ternary.PriceOffset
