import Ternary.BalanceSpreadTest

/-! Two ordered patterns and their signed classes. -/
namespace Ternary.BalanceBoth
open Cycle Lift
set_option maxHeartbeats 8440000
set_option maxRecDepth 8446

open Rustywing (Hue)
open Marshjay (Bits Colors)
open Bronzejay (Six Atlas Twice)
open TagProjection
open BalanceRigid (Grid Signed mass good bad)
open BalanceMatch (at3 Physical)
open BalanceExtend (Positive Cheap)
variable {d : Nat}
open BalanceSpread (Cell Profile Data Fees applyAt charge scale Test Cap refute)
def pack {α : Type} (a b c e f g : α) (s : Six) :=
  match s.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => e
  | 4 => f
  | _ => g

def link : Profile :=
  pack (0,0,0) (1,1,0) (1,2,0) (2,1,0) (2,2,1) (2,2,2)

def block : Profile :=
  pack (0,0,0) (0,1,0) (1,0,0) (1,1,0) (2,2,1) (2,2,2)

def linkSigns (b : Bool) : Six → Bool := pack b (!b) (!b) (!b) b b
def blockSigns (b : Bool) : Six → Bool := fun _ => b

theorem lookup (P : Six → Prop)
    (x : P 0) (y : P 1) (z : P 2) (r : P 3) (t : P 4) (u : P 5) :
    ∀ s, P s := by
  intro s
  rcases six_cases s with rfl|rfl|rfl|rfl|rfl|rfl
  · exact x
  · exact y
  · exact z
  · exact r
  · exact t
  exact u

end Ternary.BalanceBoth
