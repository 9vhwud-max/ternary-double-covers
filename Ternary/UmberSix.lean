import Ternary.UmberPrice

/-! An integer obstruction to a six-dimensional cover of size 77. -/
namespace Ternary.Umber
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill Yarrow Larch
set_option maxHeartbeats 24000000
set_option maxRecDepth 4096

/-- Three bills from the five-dimensional rigidity theorem,
and two ordinary layer inequalities. All seven variables are integers. -/
theorem obstruction {a b c t e f g : Nat}
    (m : a+b+c+t+e+f+g = 77)
    (v : a+2*b+4*c+8*t+16*e+32*f+64*g = 1458)
    (low : 6 ≤ 3*a+2*b) (mid : 54 ≤ 9*a+8*b+3*c)
    (p : 18954 ≤ 189*a+218*b+232*c+234*t+240*e+264*f+288*g)
    (q : 10062 ≤ 111*a+122*b+128*c+129*t+128*e+132*f+144*g)
    (r : 6048 ≤ 48*a+56*b+66*c+75*t+80*e+88*f+96*g) : False := by
  have i : 7311*a+2422*b+752*e ≤ 9870 := by
    have h := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 89 p)
      (Nat.mul_le_mul_left 206 q)) (Nat.mul_le_mul_left 24 r)
    clear p q r low mid
    omega
  have a0 : a=0 := by omega
  have b3 : b=3 := by omega
  have j : 2073*a+1106*b+356*c+80*e ≤ 7458 := by
    have h := Nat.add_le_add (Nat.mul_le_mul_left 56 q) (Nat.mul_le_mul_left 48 r)
    clear p q r low mid
    omega
  have c11 : c=11 := by omega
  have w : 74+51*a+22*b+2*c ≤ 5*t := by
    have h := Nat.add_le_add (Nat.mul_le_mul_left 2 q) r
    clear p q r low mid
    omega
  have z : 129*a+98*b+60*c+28*t+16*e ≤ 1906 := by
    have h := Nat.mul_le_mul_left 4 r
    clear p q r low mid
    omega
  have t34 : t=34 := by omega
  have e0 : e=0 := by omega
  omega

theorem lower6 {L : List (Box 6)} (h : Double L) : 78 ≤ L.length := by
  have u := Larch.six_new h
  by_cases m : L.length=77
  · obtain ⟨p,q,r⟩ := lifted h
    obtain ⟨i,j⟩ := layers6 h
    exact False.elim (obstruction ((size6 L).trans m) (vol6 h) i j p q r)
  omega

end Ternary.Umber
