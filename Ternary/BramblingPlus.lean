import Ternary.WoodhenPrice

/-! A rounded price for the lower mixed ranks on four axes. -/
namespace Ternary.Brambling
open Lower Chart
set_option maxHeartbeats 2520000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 4)}

theorem third_price (h : Mixed A U) :
    162 ≤ 9*C A 0+12*C A 1+13*C A 2+9*C A 3 +
      (18*C U 0+18*C U 1+12*C U 2) := by
  have q := mix_lo h (fun B => 9*C B 0+10*C B 1+6*C B 2)
    (fun B => 18*C B 0+12*C B 1) 54 (fun _ _ h' => Woodhen.price3 h')
  simp only [Hazel.cut_add,Hazel.cut_mul,count,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at q
  omega

theorem plus_arith (a b c t v w r : Nat)
    (q : 6 ≤ 3*a+2*b) (l : 12 ≤ 2*a+2*b+c+2*v)
    (u : 162 ≤ 9*a+12*b+13*c+9*t+18*v+12*w)
    (m : a+2*b+4*c+4*v+8*r=162) :
    282 ≤ 25*a+28*b+22*c+12*t+34*v+16*w := by
  by_cases h : 30≤11*a+8*b+2*v
  · omega
  by_cases j : 13≤2*a+2*b+c+2*v
  · omega
  have cases : (a=2 ∧ b=0 ∧ (v=0 ∨ v=2)) ∨ (a=0 ∧ b=3 ∧ v=1) := by
    by_cases o : a=0 <;> omega
  rcases cases with ⟨rfl,rfl,x|x⟩|⟨rfl,rfl,x⟩ <;> subst v <;> omega

theorem plus (h : Mixed A U) :
    282 ≤ 25*C A 0+28*C A 1+22*C A 2+12*C A 3+
      (50*C U 0+34*C U 1+16*C U 2) := by
  have s := triangle h
  have w := Woodhen.price4 h
  have r := third_price h
  have p := mass4 h
  have := plus_arith (C A 0+2*C U 0) (C A 1) (C A 2) (C A 3)
    (C U 1) (C U 2) (C A 3+2*C A 4+C U 2+2*C U 3+4*C U 4)
    (by omega) (by omega) (by omega) (by omega)
  omega

end Ternary.Brambling
