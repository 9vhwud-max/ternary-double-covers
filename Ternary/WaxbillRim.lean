import Ternary.WaxbillUpper

/-! A full mask and four low-rank boundary cases. -/
namespace Ternary.Waxbill
open Lower Chart
set_option maxHeartbeats 2550000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 4)}

theorem rim (a b c u v r : Nat)
    (mass : a+2*b+4*c+2*u+4*v+8*r=130)
    (l : 12≤2*a+2*b+c+4*u+2*v) (h : 6≤3*a+2*b+6*u)
    (m : a=0 → b≠1) :
    1548≤259*a+254*b+160*c+444*u+276*v ∨
      (r=15 ∧ 9*a+12*b+13*c+18*u+18*v≤67 ∧ (1492≤259*a+254*b+160*c+444*u+276*v ∨
        (a=0 ∧ b=4 ∧ c=0 ∧ u=1 ∧ v=0))) := by
  by_cases x : 8≤a+2*u
  · omega
  have y : a+2*u=0 ∨ a+2*u=2 ∨ a+2*u=4 ∨ a+2*u=6 := by omega
  rcases y with e|e|e|e
  · by_cases k : b=3 <;> omega
  · by_cases k : b=4
    · by_cases g : u=1 <;> omega
    · by_cases g : b=2 <;> omega
  · by_cases k : b=1 <;> omega
  · by_cases i : u=3
    · by_cases z : v=0 <;> omega
    · omega

theorem full (a b c t u v w y : Nat)
    (mass : a+2*b+4*c+8*t+2*u+4*v+8*w+16*y=130)
    (l : 12≤2*a+2*b+c+4*u+2*v) (h : 6≤3*a+2*b+6*u)
    (m : a=0 → b≠1) (k : t+6*y≤24)
    (j : 162≤9*a+12*b+13*c+9*t+18*u+18*v+12*w)
    (z : 46≤7*(a+2*u)+6*(b+2*v)+4*(c+2*w)) :
    6444 ≤ 307*a+350*b+352*c+328*t+540*u+468*v+384*w+432*y := by
  have p := rim a b c u v (t+w+2*y) (by omega) l h m
  rcases p with q|⟨e,lim,q⟩
  · omega
  have : t+6*y≤23 := by by_cases t0 : y≤2 <;> omega
  rcases q with q|⟨rfl,rfl,rfl,rfl,rfl⟩
  · omega
  · by_cases t0 : y≤2 <;> omega

end Ternary.Waxbill
