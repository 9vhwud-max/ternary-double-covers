import Ternary.BustardStrips

/-! Two full trigger lines at the arms of a missing corner are impossible. -/
namespace Ternary.Bustard
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
open Fruitcrow
variable {C : List (Box (d+3))} {P Q : List (Box d)}
  {a b : Fin 3} {x : Point d}

theorem corner (h : avoids C a b) (x i j) :
    cell C x a j+cell C x i b≤total C (fun u => foot u x) := by
  have t : ∀ (s u : Side) (i j : Fin 3), s.hit i*u.hit j≤1 := by
    intro s u;cases s <;> cases u <;> rename_i v w <;> revert v w <;> decide +kernel
  unfold cell;rw [←total_plus]
  apply total_le
  intro u m
  have k (i j) : entry u x i j≤foot u x := by
    have y := Nat.mul_le_mul_right (foot u x) (t u.1 u.2.1 i j)
    rw [Nat.mul_assoc,Nat.one_mul] at y;exact y
  rcases h u m with r|r
  · have z : entry u x a j=0 := by simp [entry,r,Side.hit]
    rw [z,Nat.zero_add];exact k _ _
  have z : entry u x i b=0 := by simp [entry,r,Side.hit]
  rw [z,Nat.add_zero];exact k _ _

theorem incompatible (p : Panel3 C) (t : Twice C) (h : avoids C a b) (x i j)
    (l : firstBit (Row (Face C a j)) (Nene.here x)=1)
    (r : firstBit (Row (Face C i b)) (Nene.here x)=1) : False := by
  have u := Nat.le_trans (corner h x i j) (five p t h x)
  rw [full_cell p t l,full_cell p t r] at u
  contradiction

end Ternary.Bustard
