import Ternary.ForkSolutionBlock

/-! Embedding an indexed board by fixing a complementary block. -/
namespace Ternary.GroveSeed
open Cycle Lift
set_option maxHeartbeats 9400000
set_option maxRecDepth 9406

open Greyshrike (glue glue_hit)
open ForkBoard (Floor tensor prod)
open ForkCells (rect)
variable {α β γ δ : Type} {m n k r : Nat} {R P Q S : Floor}
structure Slice (R P : Floor) where
  key : R.Key → P.Key
  box : Box R.d → Box P.d
  point : Point P.d → Point R.d
  factor : Point P.d → Nat
  inj : ∀ i j, key i=key j → i=j
  cell : ∀ i, P.box (key i)=box (R.box i)
  law : ∀ b x, hit (box b) x=factor x*hit b (point x)

def whole (R : Floor) : Slice R R where
  key := id
  box := id
  point := id
  factor := fun _ => 1
  inj := fun _ _ h => h
  cell := fun _ => rfl
  law := fun _ _ => (Nat.one_mul _).symm

theorem amount (e : Slice R P) (B : List (Box R.d)) (x : Point P.d) :
    tally (B.map e.box) x=e.factor x*tally B (e.point x) := by
  induction B with
  | nil => simp [tally]
  | cons b B ih =>
    change hit (e.box b) x+tally (B.map e.box) x=_*(hit b _+tally B _)
    rw [e.law,ih,Nat.mul_add]

end Ternary.GroveSeed
