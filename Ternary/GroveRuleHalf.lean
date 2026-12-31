import Ternary.GroveExtendNext

/-! Half-density matching for every signal on every finite board. -/
namespace Ternary.GroveRule
open Cycle Lift
set_option maxHeartbeats 9510000
set_option maxRecDepth 9516

open Greyshrike (glue glue_hit)
open ForkBoard (Floor tensor prod)
open ForkCells (rect)
variable {α β γ δ : Type} {m n k r : Nat} {R P Q S : Floor}
open GroveSeed (Slice after)
open GroveRoot (left right tagL tagR)
variable {s : R.Key → Nat} {f : P.Key → Nat} {g : Q.Key → Nat}
open GroveLabels (Shift Match column)
variable {L : List (Slice R P)} {D : List R.Key}
  {T : List (R.Key × Slice R Q)} {X : List Q.Key}
open GroveRead (Stack Level view)
variable {i z : R.Key} {Y : List P.Key}
open GroveLive (old)
open GroveEcho (layer)
open GroveExtend (Dense scale)
open ForkLetters (Clears Good)
open ForkSeat (Seat boxes)
theorem nonempty (R : Floor) : 0<R.keys.length := by
  rw [R.len]; exact Nat.two_pow_pos _

theorem positive (R : Floor) : 0<scale R :=
  Nat.mul_pos (nonempty R) (Nat.two_pow_pos _)

theorem half (R : Floor) (s : R.Key → Nat) : Dense R s := by
  rcases GroveExtend.iterate R s (scale R) with e|⟨P,f,L,h,v⟩
  · exact e
  have u := Nat.le_of_mul_le_mul_left v (positive R)
  exact ⟨P,f,L,h,by omega⟩

end Ternary.GroveRule
