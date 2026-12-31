import Ternary.MaskWeightIntegrate

/-! Detect a hit on every side and change a single letter. -/
namespace Ternary.MaskShare
open Cycle Lift
set_option maxHeartbeats 9010000
set_option maxRecDepth 9016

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
def contact (b : Box d) (x : Colors d) := hit b (input x)

theorem test (b : Box d) (x : Colors d) :
    contact b x=1 ↔ ∀ i, (coord b i).hit (x i)=1 := by
  unfold contact
  rw [Snowjay.full_iff,funext_iff]
  simp only [Snowjay.side,observe,word,form,ite_eq_left_iff]
  simp
  rfl

theorem bit (b : Box d) (x : Colors d) :
    contact b x=0 ∨ contact b x=1 := Snowjay.binary _ _

theorem distinct (e : Hue) (a b : Bool) (s : Side)
    (q : s.hit (alt e a)=1) (r : s.hit (alt e b)=1) :
    a=b ∨ s=Side.omitOne e := by
  cases s with
  | one k => revert e a b k; decide
  | omitOne k => revert e a b k; decide

theorem move {b : Box d} {x : Colors d} (p : contact b x=1)
    (i : Fin d) (a : Hue) (q : (coord b i).hit a=1) :
    contact b (put x i a)=1 := by
  apply (test _ _).mpr
  intro j
  by_cases e : j=i
  · subst j
    rwa [Larkjay.self]
  rw [Larkjay.other _ _ e]
  exact (test _ _).mp p _

end Ternary.MaskShare
