import Ternary.MyrrhPlaceReflect

/-! Conditional head labels still tile exactly. -/
namespace Ternary.MyrrhColor
open Cycle Lift
set_option maxHeartbeats 12260000
set_option maxRecDepth 12266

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
def ink (n : Nat) : Fin 3 := ⟨n%3,Nat.mod_lt _ (by decide)⟩

def side (v : Nat) (b : Bool) : Side :=
  if b then .one (ink v) else .omitOne (ink v)

def stem (P : Floor) (g : P.Key → Nat) (w : Bool × P.Key) :=
  add (side (g w.2) w.1) (P.box w.2)

theorem head {d : Nat} (p : Box d) (L : List (Box d)) (x : Point d) :
    tally (p::L) x=hit p x+tally L x := rfl

theorem sum (v : Nat) (a : Fin 3) :
    (side v false).hit a+(side v true).hit a=1 :=
  DeltaRoots.complement (.omitOne (ink v)) a

theorem pieces (g : P.Key → Nat) (a : Fin 3) (u : Point P.d) (Z : List P.Key) :
    tally ((DeltaShift.both Z).map (stem P g)) (a,u)=tally (Z.map P.box) u := by
  simp only [DeltaShift.both,DeltaShift.row,List.map_append,List.map_map]
  erw [count_join]
  induction Z with
  | nil => rfl
  | cons x Z ih =>
    simp only [List.map_cons,head,Function.comp_apply] at ih ⊢
    have t := congrArg (· * hit (P.box x) u) (sum (g x) a)
    rw [Nat.add_mul,Nat.one_mul] at t
    erw [head,head]
    simp only [stem] at ih ⊢
    erw [DeltaRoots.read,DeltaRoots.read]
    omega

end Ternary.MyrrhColor
