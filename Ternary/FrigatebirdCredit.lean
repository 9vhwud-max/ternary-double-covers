import Ternary.FrigatebirdBill

/-! A sharp rate threshold at five-axis cost 34 without a full mask. -/
namespace Ternary.Frigatebird
open Lower Chart
set_option maxHeartbeats 2560000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 5)}

theorem bill5 (h : Mixed A U) :
    35415 ≤ 1185*C A 0+1446*C A 1+1512*C A 2+1296*C A 3+864*C A 4 +
      (1785*C U 0+1738*C U 1+1522*C U 2+996*C U 3) := by
  have y := mix_lo h (fun B => 237*C B 0+243*C B 1+180*C B 2+108*C B 3)
    (fun B => 357*C B 0+256*C B 1+166*C B 2) 2361 (fun _ _ h' => bill4 h')
  simp only [Hazel.cut_add,Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at y
  omega

theorem credit (h : Mixed A U) :
    61719+226*A.length + 459*C A 0 + 154*C A 1 +
      C U 0 + 94*C U 3 + 226*C U 4 ≤ 1954*(A.length+U.length) + 1502*C U 5 := by
  have a := Nat.mul_le_mul_left 54 (Nat.le_of_eq (Kokako.mass5 h).symm)
  have b := Nat.mul_le_mul_left 10 (triangle h)
  have p := Nat.add_le_add a (Nat.add_le_add b (bill5 h))
  clear a b
  rw [Kokako.size5 A,Kokako.size5 U]
  omega

theorem no_full (h : Mixed A U) (n : A.length+U.length=34) (z : C U 5=0) :
    A.length≤20 := by
  have := credit h
  omega

end Ternary.Frigatebird
