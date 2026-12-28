import Ternary.CurrawongCuts

/-! Lift any affine one-star law simultaneously to every ordered pair. -/
namespace Ternary.Currawong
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
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}
open Bustard
variable {G : List (List (Box (d+1)))} {u v : Fin d}
open Bowerbird Shoebill
variable {U : List (List (Box (d+2)))} {C : List (Box (d+2))}

def Law (d a b w : Nat) :=
  ∀ G : List (List (Box d)), Regular G → ∀ i, w≤a*wallet G+b*sidePrice G i

variable {a b w : Nat}

theorem head (p : Law (d+1) a b w) (h : Regular U) :
    3*w+a*sidePrice U (sndIndex d)+b*costAt U 0 (sndIndex d)≤
      2*(a*wallet U)+2*(b*sidePrice U 0)+b*number U 0 (sndIndex d) := by
  let D := orderGroups (flip d) U
  have z : Regular D := ordered h _
  have f (v : Fin 3) : w≤a*wallet (sectionAt D v)+b*switchedCost U v :=
    p _ (letter z v) 0
  have r : sidePrice D 0=sidePrice U (sndIndex d) := by unfold D;rw [shift_total,start]
  have t : wallet D=wallet U := same_wallet U _
  have u := conserve z
  rw [r,t] at u
  have c := congrArg (fun y => a*y) u
  have g := Nat.mul_le_mul_left b (first_sum h)
  simp only [Nat.mul_add,Nat.mul_left_comm a 2,Nat.mul_left_comm b 2] at c g
  have := f 0;have := f 1;have := f 2
  omega

theorem transfer (p : Law (d+1) a b w) (h : Regular U) (i j : Fin (d+2)) (e : i≠j) :
    3*w+a*sidePrice U j+b*costAt U i j≤
      2*(a*wallet U)+2*(b*sidePrice U i)+b*number U i j := by
  obtain ⟨R,u,v⟩ := double_order (show (0 : Fin (d+2))≠sndIndex d from
    Ne.symm (Fin.succ_ne_zero _)) e
  have f := head p (ordered h R)
  rwa [shift_total,cost_move,same_wallet,shift_total,ordered_number,u,v] at f

end Ternary.Currawong
