import Ternary.MaskShareFlip

/-! A binary edge contained in the box is exactly a tag match. -/
namespace Ternary.MaskFlow
open Cycle Lift
set_option maxHeartbeats 9020000
set_option maxRecDepth 9026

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
def base (e : Colors d) (y : Bits d) (b : Box d) := contact b (sample e y)

def apex (e : Colors d) (y : Bits d) (i : Fin d) (b : Box d) := contact b (edge e y i)

theorem matching {e : Colors d} {y : Bits d} {i : Fin d} {b : Box d}
    (h : base e y b=1) :
    base e (flip i y) b=1 ↔ mask e b i=true := by
  have a := (test _ _).mp h
  constructor
  · intro t
    have k := (test _ _).mp t i
    unfold sample at k
    rw [MaskShare.turn] at k
    rcases MaskShare.distinct (e i) (y i) (!y i) (coord b i) (a i) k with q|q
    · cases z : y i <;> simp [z] at q
    simp [mask,Reedjay.special,word,q,Amberwing.tag]
  intro m
  have t : coord b i=Side.omitOne (e i) :=
    MaskLink.avoid (e:=e) h i (away _ _) (of_decide_eq_true m)
  apply (test _ _).mpr
  intro j
  by_cases w : j=i
  · subst j
    simp [t,Side.hit,sample,away]
  simp only [sample,still w]
  exact a j

theorem missed {e : Colors d} {y : Bits d} {i : Fin d} {b : Box d}
    (h : base e y b=1) (m : mask e b i=true) :
    apex e y i b=0 := by
  have t : coord b i=Side.omitOne (e i) :=
    MaskLink.avoid (e:=e) h i (away _ _) (of_decide_eq_true m)
  rcases MaskShare.bit b (edge e y i) with q|q
  · exact q
  have u := (test _ _).mp q i
  simp [edge,Larkjay.self,t,Side.hit] at u

end Ternary.MaskFlow
