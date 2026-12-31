import Ternary.BraidTreeValid

/-! Short moves on the still pending slots after an attachment. -/
namespace Ternary.BraidSites
open Cycle Lift
set_option maxHeartbeats 9660000
set_option maxRecDepth 9666

open Greyshrike (glue glue_hit)
open ForkBoard (Floor tensor prod)
open ForkCells (rect)
open ForkSeat (Seat atKey cross boxes pair)
open ForkChart (Trade)
open ForkRoutes (liftAt)
open GrovePath (Entry Sound body Move)
open GroveStage (Short Aligned)
open GroveReady (sumAt)
open GroveBulk (Portal)
variable {α β : Type} {m n k r t F A : Nat} {P Q : Floor}
variable {x z : P.Key} {y w : Q.Key} {E : Entry P} {V : Entry Q}
  {p : Seat P} {U : List (Seat P)}
open BraidLine (fixed branch attach)
open BraidTree (gain)
variable {C : P.Key → Entry P} {D : Q.Key → Entry Q}
  {f : P.Key → Nat} {g : Q.Key → Nat} {G j : Nat}
def Small (F : Nat) (f : P.Key → Nat) (C : P.Key → Entry P) :=
  ∀ x, ∀ p∈(C x).slots, ∀ z∈p.zone, Short F f x z

def combine (P Q : Floor) (F : Nat) (f : P.Key → Nat) (g : Q.Key → Nat) :
    (tensor P Q).Key → Nat := fun b => f b.1+F*g b.2

theorem fixedKey (u : Short F f x z) (Q : Floor) (g : Q.Key → Nat) (y : Q.Key) :
    Short F (combine P Q F f g) (x,y) (z,y) := by
  obtain ⟨t,m,e,l⟩ := u
  refine ⟨t,m,?_,?_⟩
  · change f z+F*g y=f x+F*g y+t
    omega
  rw [l]
  exact ⟨fun h => Prod.ext h rfl,fun h => (Prod.mk.inj h).1⟩

theorem inherited (u : Small F f C) (D : Q.Key → Entry Q) (g : Q.Key → Nat) :
    Small F (combine P Q F f g) (BraidTree.next C D) := by
  rintro ⟨x,y⟩ p j
  change p∈(attach (C x) y (D y)).slots at j
  rw [BraidField.tail] at j
  obtain ⟨a,l,rfl⟩ := List.mem_map.mp j
  rintro ⟨z,w⟩ h
  obtain ⟨v,rfl⟩ := (BraidField.mem _ _ _ _ _).mp h
  exact fixedKey (u x a (List.mem_of_mem_tail l) z v) _ _ _

end Ternary.BraidSites
