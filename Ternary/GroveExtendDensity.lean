import Ternary.GrovePointHorizontal

/-! A uniform increment until at least half the board is matched. -/
namespace Ternary.GroveExtend
open Cycle Lift
set_option maxHeartbeats 9500000
set_option maxRecDepth 9506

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
def scale (R : Floor) := R.keys.length*2^R.keys.length

def Ready (R : Floor) (s : R.Key → Nat) (n : Nat) :=
  ∃ P : Floor, ∃ f : P.Key → Nat, ∃ L : List (Slice R P),
    Match s f L ∧ n*P.keys.length≤scale R*L.length

theorem empty (R : Floor) (s : R.Key → Nat) : Ready R s 0 := by
  refine ⟨ForkBoard.unit,fun _ => 0,[],⟨by simp,fun _ => List.nodup_nil⟩,?_⟩
  simp

theorem advance {p q t x : Nat} (u : q≤2^p*x) (v : n*p*q≤p*2^p*t) :
    (n+1)*(p*q)≤p*2^p*(t+x) := by
  rw [Nat.succ_mul,Nat.mul_add,←Nat.mul_assoc n]
  apply Nat.add_le_add v
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ u

end Ternary.GroveExtend
