import Ternary.WaxbillAllowance

/-! Cheap full-mask sections have no ordinary square. -/
namespace Ternary.Waxbill
open Lower Chart
set_option maxHeartbeats 2550000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 4)}

theorem no_square (h : Mixed A U) (l : C A 0+C A 1=0) : C A 2≠1 := by
  intro e
  have w (i : Fin 4) : Woodhen.D A 2 i=0 := by
    have := Takahe.square_direction h (by omega) (by omega) i
    have := Woodhen.degree_le A 2 i
    omega
  have := Woodhen.degree_sum A 2
  rw [show Woodhen.D A 2=fun _ => 0 from funext w,sumI_zero] at this
  omega

theorem full_square (h : Mixed A U) (p : Small A U) (z : C U 4≠0) :
    C A 2=0 := by
  obtain ⟨l,q⟩ := p
  have m := separate h z
  have v := mass4 h
  have k := third4 h
  have t := congruence h
  have j := Woodhen.price4 h
  have y := no_square h l
  have r : 160*C A 2+444*C U 0+276*C U 1≤1612 := by omega
  clear q k
  by_cases w : C U 0=1
  · have f : C A 2≤2 := by omega
    by_cases e : C A 2=2 <;> omega
  · omega

theorem blank_top (h : Mixed A U) (p : Small A U) (c : C A 2=0)
    (z : C U 4=0) : C A 4=6 := by
  obtain ⟨l,q⟩ := p
  have v := mass4 h
  have t := triangle h
  have j := Brambling.third_price h
  have b := Woodhen.price4 h
  have r : C U 0=1 ∧ C U 3=0 ∧ C U 1≤5 := by omega
  have k : C U 1=4 := by omega
  have u := Takahe.balance h ⟨by omega,by omega,c,r.1,k⟩
  have w : 24 ≤ 3*C A 3+4*C U 2 ∧ 3*C A 3+4*C U 2 ≤ 25 := by omega
  clear q j t b
  by_cases x : C U 2=6
  · omega
  · by_cases y : C U 2=5 <;> omega

end Ternary.Waxbill
