import Ternary.PriceGridBias

/-! Three disjoint equality classes determine two endpoint prices. -/
namespace Ternary.PriceFix
open Cycle Lift
set_option maxHeartbeats 8560000
set_option maxRecDepth 8566

open Rustywing (Hue)
open Marshjay
open Larkjay
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Fernjay (Flat slope bend erase mirror)
open Bronzejay (Six Atlas Twice)
open TagProjection
open TagMass (total)
open TagAngle (Linear)
open BalanceCost (upper)
variable {d : Nat}
def part (a : Hue) (x : Colors d) := observe (fun _ => a) x

theorem triple (f : Bits d → Nat) (m : Linear f) (x : Colors d) :
    f (part 0 x)+f (part 1 x)+f (part 2 x)=
      f (fun _ => false)+f (fun _ => false)+f (fun _ => true) := by
  let C : Bits d := fun _ => true
  let E := shift C (part 2 x)
  have u : shift E (part 0 x)=part 1 x := by
    funext i
    rcases Woodjay.letters (x i) with e|e|e <;> simp [part,observe,shift,E,C,e] <;> decide
  have v : erase E (part 0 x)=(fun _ => false) := by
    funext i
    rcases Woodjay.letters (x i) with e|e|e <;> simp [part,observe,shift,erase,E,C,e] <;> decide
  have p (D : Bits d) : shift D (fun _ => false)=D := by
    funext i
    simp [shift]
  have q : erase C (part 2 x)=(fun _ => false) := by funext i; simp [C,erase]
  have a := mirror E f (fun i j e _ _ => m i j e) (part 0 x)
  have b := mirror C f (fun i j e _ _ => m i j e) (part 2 x)
  rw [u,v,p] at a
  rw [q,p] at b
  unfold E at a
  change _=f (fun _ => false)+f (fun _ => false)+f C
  omega

end Ternary.PriceFix
