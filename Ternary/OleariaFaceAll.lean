import Ternary.OleariaRemainingOne

/-! Sum over position subsets without identifying repeated tests. -/
namespace Ternary.OleariaFace
open Cycle Lift
set_option maxHeartbeats 21390000
set_option maxRecDepth 21396

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget
open OleariaFilter OleariaHold OleariaPins OleariaMinimal OleariaTrigger
open OleariaLimit OleariaSkip OleariaExtend OleariaRemaining
variable {f g : List (α → Bool) → Nat}

def face : List (α → Bool) → (List (α → Bool) → Nat) → Nat
  | [],f => f []
  | p::P,f => face P f + face P (fun S => f (p::S))

theorem recurse (p : α → Bool) (P : List (α → Bool)) (f : List (α → Bool) → Nat) :
    face (p::P) f=face P f + face P (fun S => f (p::S)) := rfl

end Ternary.OleariaFace
