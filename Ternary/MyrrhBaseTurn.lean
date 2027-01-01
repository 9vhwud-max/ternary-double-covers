import Ternary.MyrrhBaseExchange

/-! The anchored chart may change its leading pair. -/
namespace Ternary.MyrrhBase
open Cycle Lift
set_option maxHeartbeats 12270000
set_option maxRecDepth 12276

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
theorem rotate (g : P.Key → Nat) (Z : List P.Key) (v : Side)
    (a : ∀ y∈Z, y≠x → side (g y) false=v)
    (d : Z.Nodup) (t : x∈Z) (w : Point (P.d+1)) :
    tally (((reserve (P:=P) g x)::Z.map (old (P:=P) g)).map (mount P g).box) w=
      hit (add (DeltaRoots.flip v) (P.box x)) w+
      tally (layer v (Z.map P.box)) w := by
  obtain ⟨U,V,rfl⟩ := List.append_of_mem t
  have m : ∀ y∈U, side (g y) false=v := by
    intro y b
    apply a y (List.mem_append_left _ b)
    intro f
    have t := (List.pairwise_append.mp d).2.2 y b x List.mem_cons_self
    exact t f
  have n : ∀ y∈V, side (g y) false=v := by
    intro y b
    apply a y (List.mem_append_right _ (List.mem_cons_of_mem _ b))
    intro f
    exact (List.nodup_cons.mp (List.pairwise_append.mp d).2.1).1 (f ▸ b)
  rcases w with ⟨b,u⟩
  have t := two v (g x) (P.box x) b u
  simp only [List.map_cons,List.map_append,mix (P:=P) g U v m,
    mix (P:=P) g V v n]
  simp only [layer,List.map_append,List.map_cons]
  erw [head,count_join,count_join,head,head]
  let l := tally (layer v (U.map P.box)) (b,u)
  let r := tally (layer v (V.map P.box)) (b,u)
  change hit (add (side (g x) true) (P.box x)) (b,u)+
    (l+(hit (add (side (g x) false) (P.box x)) (b,u)+r))=
    hit (add (DeltaRoots.flip v) (P.box x)) (b,u)+
    (l+(hit (add v (P.box x)) (b,u)+r))
  omega

end Ternary.MyrrhBase
