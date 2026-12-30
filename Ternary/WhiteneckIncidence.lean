import Ternary.BrantBound
import Ternary.AukRigid

/-! Counting along the two exposed faces of an incomplete three-axis array. -/
namespace Ternary.Whiteneck
open Lower Chart
set_option maxHeartbeats 5730000
set_option maxRecDepth 5736

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical

variable {α : Type}

/-- Count the markers meeting a whole plane with the second letter fixed. -/
theorem page_sum (r : List α) (u v w : α → Ink) (y : Ink) :
    sum3 (fun x => sum3 (pairs3 r u v w x y)) =
      4 * shade r (fun _ => 1) v y := by
  have aux (x : Ink) : pairs3 r u v w x y =
      pairs2 r (fun a => allow (v a) y) u w x := by
    funext t
    unfold pairs3 pairs2
    apply congrArg; funext a; simp only [Nat.mul_comm,Nat.mul_assoc]
  simp only [aux,sum_row]
  have := shade_sum r (fun a => allow (v a) y) u
  simp only [sum3,shade,Nat.one_mul] at this ⊢
  omega

theorem edge_sum (r : List α) (u v w : α → Ink) (y t : Ink) :
    sum3 (fun x => pairs3 r u v w x y t) =
      2 * pairs2 r (fun _ => 1) v w y t := by
  have h (x : Ink) : pairs3 r u v w x y t =
      shade r (fun a => allow (v a) y * allow (w a) t) u x := by
    unfold shade pairs3
    apply congrArg; funext a; simp only [Nat.mul_comm,Nat.mul_assoc]
  simp only [h,shade_sum,pairs2,Nat.one_mul]

end Ternary.Whiteneck
