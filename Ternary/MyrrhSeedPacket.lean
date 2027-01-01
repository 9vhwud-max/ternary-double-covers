import Ternary.DeltaBookCovers

/-! A full row with anchored local retilings. -/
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
structure Packet (P : Floor) (k : Nat) (x : P.Key) where
  extra : List P.Key
  slots : List (Seat P)
  size : slots.length=k
  pos : 0<k
  clean : (x::extra).Nodup
  anchor : ∀ p∈slots, x∈p.zone
  reserve : ∀ p∈slots, ∀ z∈p.zone, z∈x::extra
  trade : Trade (P.box x) (extra.map P.box) (boxes slots)

def leaf (P : Floor) (x : P.Key) : Packet P 1 x where
  extra := []
  slots := [ForkSeat.atKey _ x]
  size := rfl
  pos := by decide
  clean := by simp
  anchor := by
    intro p u
    have e := List.mem_singleton.mp u
    subst p
    exact List.mem_cons_self
  reserve := by
    intro p u
    have e := List.mem_singleton.mp u
    subst p
    exact fun z v => v
  trade := ForkChart.idle _

end Ternary.MyrrhSeed
