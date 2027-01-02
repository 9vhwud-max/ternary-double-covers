import Ternary.PrimrosePowersRaised

/-! Count selections with integral include and skip weights. -/
namespace Ternary.PrimroseHalf
open Cycle Lift
set_option maxHeartbeats 23310000
set_option maxRecDepth 23316

open Lower Chart
variable {α : Type} {n k m a b d : Nat} {X Y : List α} {x : α} {u : Rat}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent NerineBudget NerineBalance NerineParity PeonyRead PeonyOrigin
open PoppyProduct ProteaPowers
open OleariaLocal OleariaTrigger OleariaScope
open NemesiaColumn NerineRail NerineWide NerineExact NerineSignal
variable {C : List (Col α)} {U V : List (Box d)}
open PrimrosePowers
def mass (a b : Nat) (X : List α) : List (α → Bool) → Nat
  | [] => X.length
  | p::P => b*mass a b X P + a*(2*mass a b (X.filter p) P)

theorem cons (a b : Nat) (X : List α) (p : α → Bool) (P : List (α → Bool)) :
    mass a b X (p::P)=b*mass a b X P+a*(2*mass a b (X.filter p) P) := rfl

end Ternary.PrimroseHalf
