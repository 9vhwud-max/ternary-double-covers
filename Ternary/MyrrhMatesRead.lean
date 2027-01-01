import Ternary.MyrrhSealCombine

/-! Decoding an extra cell or a single indexed slot. -/
namespace Ternary.MyrrhMates
open Cycle Lift
set_option maxHeartbeats 12310000
set_option maxRecDepth 12316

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
open MyrrhSeal (combine)
open MyrrhPlace (route push)
variable {g : P.Key → Nat} {A B : Packet P k x}
variable {d : ∀ y∈A.extra, y∉B.extra}
variable {t : Turns g A (arm (g x) 1)} {u : Turns g B (arm (g x) 2)}
variable {w : (mount P g).Key}

theorem extra (a : w∈(combine d t u).extra) :
    w=reserve (P:=P) g x ∨
      ∃ z, (z∈A.extra ∨ z∈B.extra) ∧ old (P:=P) g z=w := by
  rcases List.mem_cons.mp a with b|b
  · exact Or.inl b
  obtain ⟨v,l,rfl⟩ := List.mem_map.mp b
  exact Or.inr ⟨v,List.mem_append.mp l,rfl⟩

theorem read {v : Side} (a : Turns g A v)
    {p : Seat (mount P g)}
    (e : (A.slots.map (seat g A _ a))[i]?=some p)
    (b : w∈p.zone) :
    w=reserve (P:=P) g x ∨ ∃ z, route A i z ∧ old (P:=P) g z=w := by
  rw [List.getElem?_map] at e
  cases f : A.slots[i]? with
  | none => simp [f] at e
  | some q =>
    simp [f] at e
    subst p
    rw [MyrrhAtlas.zone a (List.mem_of_getElem? f)] at b
    rcases List.mem_cons.mp b with h|h
    · exact Or.inl h
    obtain ⟨v,m,rfl⟩ := List.mem_map.mp h
    exact Or.inr ⟨v,⟨q,f,m⟩,rfl⟩

end Ternary.MyrrhMates
