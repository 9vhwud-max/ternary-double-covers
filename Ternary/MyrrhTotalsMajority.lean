import Ternary.MyrrhMixHeight

/-! Strictly more than half the keys are live. -/
namespace Ternary.MyrrhTotals
open Cycle Lift
set_option maxHeartbeats 12490000
set_option maxRecDepth 12496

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
open MyrrhShelf (val score)
open GroveReady (sumAt)
open GroveStage (Short Aligned)
open GrovePath (quiet silent)
variable {m n : Nat}
theorem majority {X Y h : Nat}
    (d : 2^(h+1)*X≤2^(h+1)*Y+(2^h-1)*X) (p : 0<X) :
    X<2*Y := by
  have t : 0<2^h := Nat.two_pow_pos h
  have e : (2^h-1)*X+X=2^h*X := by
    rw [←Nat.succ_mul]
    exact congrArg (· * X) (Nat.sub_add_cancel t)
  rw [Nat.pow_succ, Nat.mul_comm (2^h) 2, Nat.mul_assoc,Nat.mul_assoc] at d
  apply Nat.lt_of_not_ge
  intro u
  have v := Nat.mul_le_mul_left (2^h) u
  rw [Nat.mul_left_comm (2^h)] at v
  omega

theorem dense (h : Nat) :
    ∃ P : Floor, ∃ D : Dial P, ∃ T : Issue P (2^h),
      Law D T (h*(h+1)) ∧ P.d+1≤(3*(h+1))^h ∧ P.keys.length<2*score T := by
  obtain ⟨P,D,T,a,b,e⟩ := MyrrhMix.height h (h+1) (Nat.succ_pos _)
  exact ⟨P,D,T,a,b,majority e (MyrrhRead.mass P)⟩

end Ternary.MyrrhTotals
