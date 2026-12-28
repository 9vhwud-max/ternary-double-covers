import Ternary.TakaheFive

/-! An ordinary-cube price with zero full-rank coefficients. -/
namespace Ternary.Waxbill
open Lower Chart
set_option maxHeartbeats 2550000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 4)}

theorem low (c t v w r : Nat)
    (tri : 12≤2*c+3*v) (l : 8≤c+2*v)
    (j : 144≤13*c+9*t+18*v+12*w)
    (p : c+v+2*t+2*w+4*r=40)
    (u : c=0 → v=4 → 18≤2*t+3*w) :
    576 ≤ 55*c+33*t+72*v+48*w := by
  by_cases k : 6≤c+w
  · omega
  by_cases g : c=0
  · subst c
    by_cases y : v=4
    · have := u rfl y
      omega
    · by_cases x : v=6 <;> omega
  · have z : c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 := by omega
    rcases z with rfl|rfl|rfl|rfl|rfl
    · omega
    · omega
    · have x : w=0 ∨ w=1 ∨ w=2 := by omega
      rcases x with rfl|rfl|rfl <;> omega
    · omega
    · omega

theorem upper (h : Mixed A U) :
    1362 ≤ 129*C A 0+134*C A 1+110*C A 2+66*C A 3+
      (210*C U 0+144*C U 1+96*C U 2) := by
  have q := triangle h
  have w := Woodhen.price4 h
  have j := Brambling.third_price h
  have u := congruence h
  by_cases x : 306≤81*(C A 0+2*C U 0)+72*C A 0+102*C A 1
  · omega
  have r : C A 0=0 ∧ C U 0=1 ∧ C A 1=0 := by omega
  have v := mass4 h
  have t := first4 h
  have l := low (C A 2) (C A 3) (C U 1) (C U 2) (C A 4+C U 3+2*C U 4)
    (by omega) (by omega) (by omega) (by omega)
    (fun c m => Takahe.balance h ⟨r.1,r.2.2,c,r.2.1,m⟩)
  omega

end Ternary.Waxbill
