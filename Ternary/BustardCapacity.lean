import Ternary.BustardTable

/-! A full trigger costs three projected occurrences. -/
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

theorem cell_max (p : Panel3 C) (t : Twice C) (x a b) : cell C x a b≤3 := by
  have y := trace_sum (Face C a b) (Nene.here x)
  rw [double_sum (face_pair p a b),Nene.trace_point,face_cell] at y
  have w (v : Fin 3) :
      total (Face C a b) (vol (d:=d+1) (some v,Nene.here x))≤2 := by
    change total (Face C a b) (vol (Nene.here (d:=d+1) (v,x)))≤2
    refine Nat.le_trans (Nat.le_of_eq (Nene.trace_point (Face C a b) (v,x))) ?_
    have := face_twice t a b (v,x);omega
  have := w 0;have := w 1;have := w 2;omega

theorem full_cell (p : Panel3 C) (t : Twice C)
    (g : firstBit (Row (Face C a b)) (Nene.here x)=1) :
    cell C x a b=3 := by
  have y := Nene.full_line (even (face_twice t a b)) (face_pair p a b) (Nene.here x)
  rw [double_sum (face_pair p a b),Nene.trace_point,face_cell,g] at y
  have := cell_max p t x a b;omega

theorem blank_cell (h : avoids C a b) (x) : cell C x a b=0 := by
  have q (u) (m : u∈C) : entry u x a b≤0 := by
    rcases h u m with t|t <;> simp [entry,t,Side.hit]
  have t := total_le _ _ _ q
  rw [total_const,Nat.zero_mul] at t
  exact Nat.eq_zero_of_le_zero t

end Ternary.Bustard
