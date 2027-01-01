import Ternary.MyrrhBaseTurn

/-! A conditional leading pair on an anchored zone. -/
namespace Ternary.MyrrhAtlas
open Cycle Lift
set_option maxHeartbeats 12280000
set_option maxRecDepth 12286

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
open MyrrhColor (mount side arm head)
open MyrrhBase (old reserve)
def Turns (g : P.Key → Nat) (A : Packet P k x) (v : Side) :=
  ∀ y∈A.extra, side (g y) false=v

theorem localCut (g : P.Key → Nat) (A : Packet P k x) (v : Side)
    (t : Turns g A v) (p : Seat P) (m : p∈A.slots) :
    ForkCut.Extract
      ((reserve (P:=P) g x::p.zone.map (old (P:=P) g)).map (mount P g).box)
      (add v p.live) := by
  obtain ⟨C,n,f⟩ := p.cut
  refine ⟨add (DeltaRoots.flip v) (P.box x)::layer v C,?_,?_⟩
  · erw [List.length_cons,DeltaRoots.length,List.length_map,List.length_cons,List.length_map]
    rw [List.length_map] at n
    omega
  have b : ∀ y∈p.zone, y≠x → side (g y) false=v := by
    intro y a e
    exact t y ((List.mem_cons.mp (A.reserve p m y a)).resolve_left e)
  rintro ⟨i,u⟩
  erw [MyrrhBase.rotate (P:=P) g p.zone v b p.distinct (A.anchor p m),
       head,DeltaRoots.count,DeltaRoots.count,DeltaRoots.read,DeltaRoots.read,f,Nat.mul_add]
  omega

theorem distinct (g : P.Key → Nat) (x : P.Key) {U : List P.Key} (d : U.Nodup) :
    (reserve (P:=P) g x::U.map (old (P:=P) g)).Nodup := by
  rw [List.nodup_cons]
  refine ⟨?_,GroveSpine.inject _ d (fun _ _ h => (Prod.mk.inj h).2)⟩
  intro a
  obtain ⟨w,_,h⟩ := List.mem_map.mp a
  cases h

end Ternary.MyrrhAtlas
