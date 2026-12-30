import Ternary.GreyshrikeGrid

/-! Physical split into a root block and two branches. -/
namespace Ternary.Greyshrike
open Cycle Lift
set_option maxHeartbeats 6370000
set_option maxRecDepth 6376

variable {α β γ δ ε : Type} {d t : Nat}

def glue {r : Nat} : {n : Nat} → Box n → Box r → Box (r+n)
  | 0, _, c => c
  | n+1, b, c => (b.1,glue (n:=n) b.2 c)

theorem glue_hit {r : Nat} (b : Box t) (c : Box r) (x : Point (r+t)) :
    hit (glue b c) x = hit b (splitPoint r t x).1 * hit c (splitPoint r t x).2 := by
  induction t with
  | zero => simp [glue,hit,splitPoint]
  | succ n ih =>
    change b.1.hit x.1 * hit (glue b.2 c) x.2 =
      (b.1.hit x.1 * hit b.2 (splitPoint r n x.2).1) * hit c (splitPoint r n x.2).2
    rw [ih b.2 x.2, Nat.mul_assoc]

def trio (a : Box t) (l r : Box d) : Box (d+d+t) := glue a (glue l r)
def cube (A : List (Box t)) (L R : List (Box d)) : List (Box (d+d+t)) :=
  (grid A L R).map fun z => trio z.1 z.2.1 z.2.2

def view3 (d t : Nat) (x : Point (d+d+t)) : Point t × Point d × Point d :=
  let v := splitPoint (d+d) t x
  (v.1, splitPoint d d v.2)

theorem trio_hit (a : Box t) (l r : Box d) (x : Point (d+d+t)) :
    hit (trio a l r) x = hit a (view3 d t x).1 *
      (hit l (view3 d t x).2.1 * hit r (view3 d t x).2.2) := by
  rw [trio,glue_hit,glue_hit]
  rfl

theorem cube_length (A : List (Box t)) (L R : List (Box d)) :
    (cube A L R).length = A.length * (L.length * R.length) := by
  rw [cube, List.length_map, grid_length]

theorem tally_one (b : Box d) (x : Point d) : tally [b] x = hit b x := by simp [tally]

theorem cube_tally (A : List (Box t)) (L R : List (Box d)) (x : Point (d+d+t)) :
    tally (cube A L R) x = tally A (view3 d t x).1 *
      (tally L (view3 d t x).2.1 * tally R (view3 d t x).2.2) := by
  have small (a : Box t) (l : Box d) :
      tally (cube [a] [l] R) x = hit a (view3 d t x).1 *
        (hit l (view3 d t x).2.1 * tally R (view3 d t x).2.2) := by
    induction R with
    | nil => simp [cube,grid,tally]
    | cons r R ih =>
      rw [cube,grid_third,List.map_cons]
      change hit (trio a l r) x + tally (cube [a] [l] R) x = _
      rw [trio_hit,ih]
      simp [tally,Nat.mul_add]
  have middle (a : Box t) :
      tally (cube [a] L R) x = hit a (view3 d t x).1 *
        (tally L (view3 d t x).2.1 * tally R (view3 d t x).2.2) := by
    induction L with
    | nil => simp [cube,grid,tally]
    | cons l L ih =>
      rw [cube,grid_second,List.map_append,count_join]
      change tally (cube [a] [l] R) x + tally (cube [a] L R) x = _
      rw [small,ih]
      simp [tally,Nat.add_mul,Nat.mul_add]
  induction A with
  | nil => simp [cube,grid,tally]
  | cons a A ih =>
    rw [cube,grid_first,List.map_append,count_join]
    change tally (cube [a] L R) x + tally (cube A L R) x = _
    rw [middle,ih]
    simp [tally,Nat.add_mul]

end Ternary.Greyshrike
