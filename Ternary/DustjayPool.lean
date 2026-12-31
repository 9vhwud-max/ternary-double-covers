import Ternary.WindjayMixed

/-! Sum the binary tests over all occurrences. -/
namespace Ternary.Dustjay
open Cycle Lift
set_option maxHeartbeats 7210000
set_option maxRecDepth 7216

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total)
open Waterjay (coord)
open Marshjay Larkjay
variable {d k : Nat}
open Greenjay
open Inkbird (Square Margins)
open Amberjay
open Windjay Fernjay

def pool (L : List (Box d)) (e : Colors d) (x : Bits d) : Nat :=
  (L.map (fun b => ticket e b x)).sum

theorem pool_cons (b : Box d) (L : List (Box d)) (e : Colors d) (x : Bits d) :
    pool (b::L) e x=ticket e b x+pool L e x := rfl

theorem pool_area (L : List (Box d)) (e : Colors d) :
    area (pool L e)=2^d*L.length := by
  induction L with
  | nil =>
    have p : pool ([] : List (Box d)) e=fun _ => 0 := rfl
    rw [p,Marshjay.const,List.length_nil]
  | cons b L ih =>
    have p : pool (b::L) e=fun x => ticket e b x+pool L e x := rfl
    rw [p,Marshjay.add,Windjay.uniform,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem pool_bend (L : List (Box d)) (e : Colors d) (x : Bits d) (i j : Fin d) :
    bend (pool L e) i j x=(L.map (fun b => bend (ticket e b) i j x)).sum := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    rw [List.map_cons,List.sum_cons,←ih]
    simp only [bend,slope,pool_cons,Int.natCast_add]
    omega

theorem compare {α : Type} (L : List α) (p q : α → Int)
    (h : ∀ a∈L, p a=4*q a) : (L.map p).sum=4*(L.map q).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,
      ih (fun b s => h b (List.mem_cons_of_mem _ s)),h a (by simp),Int.mul_add]

end Ternary.Dustjay
