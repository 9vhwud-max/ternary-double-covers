import Ternary.MyrrhGuessSpan

/-! Full decoding law for the active gate. -/
namespace Ternary.MyrrhGuess
open Cycle Lift
set_option maxHeartbeats 12380000
set_option maxRecDepth 12386

open ForkBoard (Floor tensor)
open ForkCells (rect)
open ForkSeat (Seat boxes)
open ForkChart (Trade)
open GrovePath (Entry Sound Move)
open GroveSeed (Slice)
open GroveSum (embed)
open DeltaRoots (add layer)
variable {P Q : Floor} {k r h R j i : Nat}
variable {x y z : P.Key}
open MyrrhSeed (Packet)
open MyrrhPlace (route push)
open MyrrhCrown (node fork steps)
variable {d F : Nat}
open MyrrhSignal (Dial Issue Range Law Clue meter)
variable {D : Dial P} {T : Issue P k} {A : Packet P k x} {B : Packet P k y}
open MyrrhCode (candidate)
theorem law (u : Law D T F) (m : 0<j) (s : j≤R) :
    Law (meter D k R j) (candidate u) (R+F) where
  ranges := by
    intro x p
    constructor
    · exact fun _ a => (rise u m s a).1
    · exact fun _ a => ⟨(rise u m s a).2.1,(rise u m s a).2.2.1⟩
    · exact fun _ a => ⟨(rise u m s a).2.2.2.1,(rise u m s a).2.2.2.2.1⟩
  same := by
    rintro ⟨t,x,y⟩ ⟨g,v,w⟩ z p q a b eq h
    obtain ⟨rfl,c,d⟩ := (MyrrhCode.readyI _ _ _ _).mp p
    obtain ⟨rfl,e,f⟩ := (MyrrhCode.readyI _ _ _ _).mp q
    rw [MyrrhCode.packet u p c d] at a h
    rw [MyrrhCode.packet u q e f] at b h
    obtain ⟨rfl,rfl⟩ := MyrrhCode.agree u a b eq h
    rfl

end Ternary.MyrrhGuess
