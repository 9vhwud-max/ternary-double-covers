import Ternary.PeonyReadFairness

/-! Store the exact cap with the sample and the trigger delay. -/
namespace Ternary.PeonyRead
open Cycle Lift
set_option maxHeartbeats 22080000
set_option maxRecDepth 22086

open Lower Chart
open NerineEvent NerineRegion NerineBudget NerineBalance NerineSift
open NerinePaths NerineUniform NerineSupport NerineFault NerineParity
variable {α : Type} {X : List α} {x y z : α} {k n m : Nat}
variable {P Q R S T U V B G H L : List (α → Bool)}
variable {p q r s t : α → Bool}
open PeonyOrder
open PeonyTransport
structure Safe (X : List α) (P : List (α → Bool)) (k : Nat) : Prop where
  pos : 0<X.length
  exacts : Integral X P
  cap : ∀ S, S.Sublist P → bill X S≤2*X.length
  delay : ∀ S, S.Sublist P → bill X S=2*X.length → k≤S.length

theorem shorten (h : Safe X P k) (e : Q.Sublist P) : Safe X Q k :=
  ⟨h.pos,sub h.exacts e,fun _ a => h.cap _ (a.trans e),
    fun _ a => h.delay _ (a.trans e)⟩

end Ternary.PeonyRead
