import Ternary.BraidTreeStop

/-! Every attachment gives a sound entry at the product key. -/
namespace Ternary.BraidTree
open Cycle Lift
set_option maxHeartbeats 9650000
set_option maxRecDepth 9656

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
theorem active (e : Sound x E) (v : Sound y V) :
    0<(attach E y V).stop.length := by
  cases j : E.slots with
  | nil =>
    rw [idle j]
    have d := e.positive
    rw [j,List.length_nil] at d
    omega
  | cons p U =>
    rw [paying j]
    have d := positive v
    omega

theorem sound (e : Sound x E) (v : Sound y V) :
    Sound (x,y) (attach E y V) := by
  have n := active e v
  exact ⟨BraidRoll.distinct e v,BraidField.inside e y V,by omega,BraidBox.pay e v⟩

def next (C : P.Key → Entry P) (D : Q.Key → Entry Q) :
    (tensor P Q).Key → Entry (tensor P Q) := fun z => attach (C z.1) z.2 (D z.2)

theorem applies {C : P.Key → Entry P} {D : Q.Key → Entry Q}
    (u : ∀ x, Sound x (C x)) (v : ∀ y, Sound y (D y)) :
    ∀ z, Sound z (next C D z) := fun z => sound (u z.1) (v z.2)

end Ternary.BraidTree
