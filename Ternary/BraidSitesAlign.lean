import Ternary.BraidSitesSignals

/-! Alignment at common slot indices is inherited by all later rows. -/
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
theorem aligned (u : Aligned f C) (F : Nat) (D : Q.Key → Entry Q) (g : Q.Key → Nat) :
    Aligned (combine P Q F f g) (BraidTree.next C D) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ i p q s t ⟨z,w⟩ a b e
  change (attach (C x) y (D y)).slots[i]?=some p at s
  change (attach (C x') y' (D y')).slots[i]?=some q at t
  obtain ⟨p₀,j,rfl⟩ := BraidField.locate s
  obtain ⟨q₀,l,rfl⟩ := BraidField.locate t
  obtain ⟨d,h⟩ := (BraidField.mem p₀ z Q y w).mp a
  obtain ⟨d',h'⟩ := (BraidField.mem q₀ z Q y' w).mp b
  subst w
  subst y'
  change f x+F*g y=f x'+F*g y at e
  have i₁ := u x x' (i+1) p₀ q₀ j l z d d' (Nat.add_right_cancel e)
  exact Prod.ext i₁ rfl

theorem reduced (m : ∀ x, (C x).slots.length≤j+1) (D : Q.Key → Entry Q) :
    ∀ z, (BraidTree.next C D z).slots.length≤j := by
  rintro ⟨x,y⟩
  change (attach (C x) y (D y)).slots.length≤j
  rw [BraidField.length]
  have := m x
  omega

end Ternary.BraidSites
