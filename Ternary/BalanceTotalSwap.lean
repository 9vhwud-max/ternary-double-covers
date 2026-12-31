import Ternary.BalanceLiftBalance

/-! Compare the readings at the two chosen letters. -/
namespace Ternary.BalanceTotal
open Cycle Lift
set_option maxHeartbeats 8220000
set_option maxRecDepth 8226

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
open Bronzejay (Twice Balanced)
open Fernjay (erase mirror)
open BalanceWeight (Outside)
open BalanceCost (upper)
open BalanceSupport (Mark Valid Affine marked reserve)
open BalanceParity (tallyD)
open BalanceEdges (term coeff above high high_same)
open BalanceLift (Exhausted line fee)
theorem swap_fee {D : Bits d} {f : Bits d → Nat}
    (h : Flat D f) (z : ∀ y, f (upper D y)=0)
    (y : Bits d) {i : Fin d} (m : D i=true) (a b : Bool) :
    f (put y i a)+term D f (put y i b) i=f (put y i b)+term D f (put y i a) i := by
  have k := BalanceEdges.diff h z y m
  unfold coeff at k
  cases a <;> cases b <;> simp [term,self,m,coeff,high_same _ _ m] <;> omega

theorem each {W : Atlas d} {g : Tables d} {E : Bits d} {e r : Colors d}
    (p : Affine W g E e r) (z : Exhausted W g E e r)
    (x : Colors d) {i : Fin d} (b : E i=true) (s : Six) :
    g s (observe (W s) (put x i (e i)))+fee W g E e r (put x i (r i)) s i=
    g s (observe (W s) (put x i (r i)))+fee W g E e r (put x i (e i)) s i := by
  simp only [fee,see_edit]
  by_cases m : Mark E e r (W s) i=true
  · exact swap_fee (p s) (z s) _ m _ _
  have a : e i≠W s i := fun u => m ((marked E e r (W s) i).mpr ⟨b,.inl u.symm⟩)
  have k : r i≠W s i := fun u => m ((marked E e r (W s) i).mpr ⟨b,.inr u.symm⟩)
  simp only [a,k,decide_false]

end Ternary.BalanceTotal
