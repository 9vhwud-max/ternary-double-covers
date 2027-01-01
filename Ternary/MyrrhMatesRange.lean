import Ternary.MyrrhMatesRead

/-! The index alone selects the arm. -/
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

theorem branch (a : route (combine d t u) i w) :
    w=reserve (P:=P) g x ∨ ∃ z, old (P:=P) g z=w ∧
        ((i<k ∧ route A i z) ∨ (k≤i ∧ route B (i-k) z)) := by
  obtain ⟨p,e,h⟩ := a
  change (A.slots.map (seat g A _ t)++B.slots.map (seat g B _ u))[i]?=some p at e
  have l : (A.slots.map (seat g A _ t)).length=k := (List.length_map _).trans A.size
  by_cases v : i<k
  · rw [List.getElem?_append_left (l.symm ▸ v)] at e
    rcases read t e h with m|⟨z,r,q⟩
    · exact Or.inl m
    exact Or.inr ⟨z,q,Or.inl ⟨v,r⟩⟩
  have n := Nat.le_of_not_lt v
  rw [List.getElem?_append_right (l.symm ▸ n),l] at e
  rcases read u e h with m|⟨z,r,q⟩
  · exact Or.inl m
  exact Or.inr ⟨z,q,Or.inr ⟨n,r⟩⟩

end Ternary.MyrrhMates
