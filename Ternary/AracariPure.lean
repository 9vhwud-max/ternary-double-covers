import Ternary.AracariClean

/-! Eliminate the last high ranks at a saturated full-mask section. -/
namespace Ternary.Aracari
open Lower Chart
set_option maxHeartbeats 2530000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 5)}

theorem clean (h : Mixed A U) (s : C A 0+C A 1+C A 2=0)
    (m : C U 0=1) (q :
    275*C A 0+358*C A 1+404*C A 2+392*C A 3+352*C A 4+320*C A 5 +
      (520*C U 0+512*C U 1+448*C U 2+384*C U 3+384*C U 4) = 13320) (z : 0<C U 5) : A.length=0 := by
  have g := separate h (Nat.ne_of_gt z)
  have p := all_points h s m q
  have j := Brambling.short5 h
  have k := cap5 h
  have t := Kokako.mass5 h
  have b := Kokako.size5 A
  have z1 : C U 5=1 := by clear q j t; omega
  have s0 : C A 0=0 := by clear q j t; omega
  have s1 : C A 1=0 := by clear q j t; omega
  have s2 : C A 2=0 := by clear q j t; omega
  clear s z
  simp only [s0,s1,s2,m,g,p,z1,Nat.mul_zero,Nat.zero_add,Nat.add_zero,Nat.reduceMul,Nat.reduceAdd] at k j q t b
  have eq : 4*C A 4+48*C U 4+80=25*C A 3+32*C U 2 := by omega
  clear t q
  have x : 3*C A 3+4*C U 2≥40 := by omega
  have r : C U 4=5 := by omega
  omega

end Ternary.Aracari
