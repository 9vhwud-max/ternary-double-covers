import Ternary.MyrrhSeedPacket

/-! Every zone contains its original key, and the row is sound. -/
namespace Ternary.MyrrhSeed
open Cycle Lift
set_option maxHeartbeats 12240000
set_option maxRecDepth 12246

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
variable (A : Packet P k x)

def row : Entry P := ⟨A.extra,A.slots,[]⟩

theorem sound : Sound x (row A) where
  distinct := A.clean
  inside := A.reserve
  positive := by
    change 0<A.slots.length+0
    rw [A.size,Nat.add_zero]
    exact A.pos
  trade := by
    change Trade _ _ (boxes A.slots++[])
    rw [List.append_nil]
    exact A.trade

theorem away (e : y∈A.extra) : y≠x :=
  fun a => (List.nodup_cons.mp A.clean).1 (a ▸ e)

theorem reach (i : Nat) (z : P.Key) :
    (∃ p, A.slots[i]?=some p ∧ z∈p.zone) →
    z=x ∨ z∈A.extra := by
  rintro ⟨p,t,m⟩
  exact List.mem_cons.mp (A.reserve p (List.mem_of_getElem? t) z m)

end Ternary.MyrrhSeed
