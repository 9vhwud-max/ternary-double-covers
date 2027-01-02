import Ternary.PeonyFeedAdd

/-! Record each residual answer by two sublists and a sign. -/
namespace Ternary.PeonyExtend
open Cycle Lift
set_option maxHeartbeats 22160000
set_option maxRecDepth 22166

open Lower Chart
open NerineEvent NerineRegion NerineBudget NerineBalance NerineSift
open NerinePaths NerineUniform NerineSupport NerineFault NerineParity
variable {α : Type} {X : List α} {x y z : α} {k n m : Nat}
variable {P Q R S T U V B G H L : List (α → Bool)}
variable {p q r s t : α → Bool}
open PeonyOrder
open PeonyTransport
open PeonyRead
open PeonySafe
open PeonyGate
open PeonyRoot
open PeonyOrigin
open PeonyChoose
open PeonyRest
open PeonyFeed
structure Entry (α : Type) where
  out : α → Bool
  arm : List (α → Bool)
  leg : List (α → Bool)
  sign : Bool

def Rule (X : List α) (R B : List (α → Bool)) (a : Entry α) :=
  a.arm.Sublist R ∧ a.leg.Sublist B ∧
  ∀ x∈X, a.out x=(a.sign == code (a.arm++a.leg) x)

theorem read (h : Maximal X p R B Q) (a : q∈Q) :
    ∃ d : Entry α, d.out=q ∧ Rule X R B d := by
  obtain ⟨S,t,b,w⟩ := NerineForced.decode h.1.fair (single h.1 a) (h.2 _ a)
  obtain ⟨U,V,rfl,l,r⟩ := List.sublist_append_iff.mp t
  exact ⟨⟨q,U,V,b⟩,rfl,l,r,w⟩

end Ternary.PeonyExtend
