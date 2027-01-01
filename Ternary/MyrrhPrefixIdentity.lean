import Ternary.MyrrhTracebackRecurrence

/-! Conservation for the exact geometric success rate. -/
namespace Ternary.MyrrhPrefix
open Cycle Lift
set_option maxHeartbeats 12460000
set_option maxRecDepth 12466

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
variable {E : Dial Q} {U : Issue Q k} {w v u : Q.Key}
open MyrrhWidth (west east wRoute eRoute wRange eRange wChange eChange join)
variable {S : P.Key → Bool}
open MyrrhCake (choose casesOf westEq eastEq)
open MyrrhStack (Flag Block cross)
open MyrrhCode (candidate)
open MyrrhChain (put)
open GroveReady (sumAt)
variable {α β : Type}
open MyrrhShelf (val score pair rows)
open MyrrhTraceback (count putSize)
theorem nextCount {a b c x y : Nat}
    (e : c*b*y+a*x=c*a*x) :
    (c*2)*b*(a*x+b*y)+a*(2*b*x)=(c*2)*a*(2*b*x) := by
  calc
    _ = 2*b*(c*a*x+(c*b*y+a*x)) := by
      simp only [Nat.mul_add]
      ac_rfl
    _ = (c*2)*a*(2*b*x) := by
      rw [e,←Nat.two_mul]
      ac_rfl

def Audit (T : Issue P k) (U : Issue Q (2*k)) (i : Nat) : Prop :=
  Q.d=i*(P.d+P.d+1) ∧
  2^i*(P.keys.length*P.keys.length)*score U+(score T*score T)*Q.keys.length=
    2^i*(score T*score T)*Q.keys.length

theorem extend {U : Issue Q (2*k)} (a : Law D T F) (h : Audit T U i) :
    Audit T (put a U) (i+1) := by
  constructor
  · change Q.d+(P.d+P.d+1)=(i+1)*(P.d+P.d+1)
    rw [h.1,Nat.succ_mul]
  rw [putSize D,count,Nat.pow_succ]
  exact nextCount h.2

end Ternary.MyrrhPrefix
