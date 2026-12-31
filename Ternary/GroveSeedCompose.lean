import Ternary.GroveSeedSlice

/-! Composing physical slice embeddings. -/
namespace Ternary.GroveSeed
open Cycle Lift
set_option maxHeartbeats 9400000
set_option maxRecDepth 9406

open Greyshrike (glue glue_hit)
open ForkBoard (Floor tensor prod)
open ForkCells (rect)
variable {α β γ δ : Type} {m n k r : Nat} {R P Q S : Floor}
def after (u : Slice P Q) (e : Slice R P) : Slice R Q where
  key := fun z => u.key (e.key z)
  box := fun b => u.box (e.box b)
  point := fun x => e.point (u.point x)
  factor := fun x => u.factor x*e.factor (u.point x)
  inj := fun i j h => e.inj i j (u.inj _ _ h)
  cell := fun i => by rw [u.cell,e.cell]
  law := fun b x => by rw [u.law,e.law,Nat.mul_assoc]

theorem act (u : Slice P Q) (e : Slice R P) (z : R.Key) :
    (after u e).key z=u.key (e.key z) := rfl

theorem cells (e : Slice R P) (Z : List R.Key) :
    (Z.map e.key).map P.box=(Z.map R.box).map e.box := by
  simp only [List.map_map,Function.comp_def,e.cell]

end Ternary.GroveSeed
