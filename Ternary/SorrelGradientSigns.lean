import Ternary.SorrelGradientOrthogonal

/-! Factoring the sign of a triple through a pair word. -/
namespace Ternary.SorrelGradient
open Cycle Lift
set_option maxHeartbeats 13820000
set_option maxRecDepth 13826

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable {w : Code ι α} {x y z : ι} {e q : ι×ι}
open TraceLine (Apart)
open SorrelRows (good)
open SorrelTags (Sep)
open SorrelPairs (word label Slot)
open SorrelDoubleton (alphabet)
def cross (a b c : Letter) : Rat :=
  if a≠b ∧ a≠c ∧ b≠c then -1 else 1

theorem triple : ∀ a b c : Letter,
    cross a b c=phase (some a) (label b c)*phase (some b) (some c) := by decide +kernel

def sign3 (I : List α) (x y z : α → Letter) :=
  prodQ I (fun i => cross (x i) (y i) (z i))

def sign2 (I : List α) (x y : α → Letter) :=
  prodQ I (fun i => phase (some (x i)) (some (y i)))

def row (I : List α) (x : α → Letter) (v : List Slot) :=
  across (fun i => phase (some (x i))) I v

theorem split (I : List α) (w : Code ι α) (x : ι) (e : ι×ι) :
    sign3 I (w x) (w e.1) (w e.2)=
      row I (w x) (word I w e)*sign2 I (w e.1) (w e.2) := by
  unfold sign3 row word sign2
  induction I with
  | nil => simp [SorrelProduct.nil,across]
  | cons i I ih =>
    rw [SorrelProduct.cons,triple,ih,List.map_cons,across,SorrelProduct.cons]
    grind

end Ternary.SorrelGradient
