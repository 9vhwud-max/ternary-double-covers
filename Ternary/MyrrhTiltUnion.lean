import Ternary.MyrrhTiltCount

/-! Actual charts and absence of repeated keys. -/
namespace Ternary.MyrrhTilt
open Cycle Lift
set_option maxHeartbeats 12290000
set_option maxRecDepth 12296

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
open MyrrhAtlas (Turns seat)
variable {g : P.Key → Nat} {A B : Packet P k x}

theorem tilt (t : Turns g A (arm (g x) 1)) (u : Turns g B (arm (g x) 2)) :
    Trade ((mount P g).box (old (P:=P) g x))
      ((reserve (P:=P) g x::(A.extra++B.extra).map (old (P:=P) g)).map (mount P g).box)
      (boxes (A.slots.map (seat g A _ t)++B.slots.map (seat g B _ u))) := by
  rw [List.map_append,List.map_cons,List.map_append,
      MyrrhBase.mix (P:=P) g A.extra _ t,MyrrhBase.mix (P:=P) g B.extra _ u,
      ForkSeat.lists,MyrrhAtlas.live,MyrrhAtlas.live]
  exact join (g x) (P.box x) (lift _ A.trade) (lift _ B.trade)

theorem unionClean (g : P.Key → Nat) (A B : Packet P k x)
    (d : ∀ y∈A.extra, y∉B.extra) :
    (old (P:=P) g x::reserve (P:=P) g x::
      (A.extra++B.extra).map (old (P:=P) g)).Nodup := by
  have m := List.nodup_cons.mp A.clean
  have n := List.nodup_cons.mp B.clean
  rw [List.nodup_cons]
  refine ⟨?_,MyrrhAtlas.distinct (P:=P) g _ ?_⟩
  · intro e
    rcases List.mem_cons.mp e with e|e
    · cases e
    obtain ⟨y,h,t⟩ := List.mem_map.mp e
    have a : y=x := (Prod.mk.inj t).2
    subst y
    exact (List.mem_append.mp h).elim m.1 n.1
  apply List.pairwise_append.mpr
  exact ⟨m.2,n.2,fun y t z u e => d y t (e.symm ▸ u)⟩

end Ternary.MyrrhTilt
