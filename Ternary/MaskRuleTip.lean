import Ternary.MaskGridCompanion

/-! The common upper point supports at most one vertex per companion. -/
namespace Ternary.MaskRule
open Cycle Lift
set_option maxHeartbeats 9060000
set_option maxRecDepth 9066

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
def tip (e : Colors d) (b : Box d) (y : Bits d) : Colors d :=
  fun i => if mask e b i then e i else sample e y i

theorem exterior {e : Colors d} {b : Box d} {y z : Bits d} {i : Fin d}
    (p : base e y b=1) (q : base e z b=1) (r : mask e b i=false) : y i=z i := by
  rcases MaskShare.distinct (e i) (y i) (z i) (coord b i)
    ((test _ _).mp p i) ((test _ _).mp q i) with h|h
  · exact h
  simp [mask,Reedjay.special,word,h,Amberwing.tag] at r

theorem stable {e : Colors d} {b : Box d} {y z : Bits d}
    (p : base e y b=1) (q : base e z b=1) : tip e b y=tip e b z := by
  funext i
  cases h : mask e b i
  · simp [tip,h,sample,exterior p q h]
  simp [tip,h]

theorem unique {e : Colors d} {b c : Box d} {y z : Bits d}
    (p : base e y b=1) (q : base e z b=1) (u : base e y c=1) (v : base e z c=1)
    (t : contact c (tip e b y)=1) : y=z := by
  funext i
  cases h : mask e b i
  · exact exterior p q h
  rcases MaskShare.distinct (e i) (y i) (z i) (coord c i)
    ((test _ _).mp u i) ((test _ _).mp v i) with a|a
  · exact a
  have k := (test _ _).mp t i
  simp [tip,h,a,Side.hit] at k

end Ternary.MaskRule
