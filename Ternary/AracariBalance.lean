import Ternary.AracariDescent

/-! Prices with opposite full-mask coefficients and their equality cases. -/
namespace Ternary.Aracari
open Lower Chart
set_option maxHeartbeats 2530000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 6)}

theorem positive (h : Mixed A U) :
    60480 + 480*C A 0 + 320*C A 1 + 180*C A 2 + 72*C A 3 +
        24*C U 3 + 96*C U 4 ≤ 960*(A.length+U.length+C U 6) := by
  have q := plus6 h
  have p := tri6 h
  have r := mass6 h
  rw [size6 A,size6 U]
  omega

theorem negative (h : Mixed A U) :
    120960 + 1920*C U 6 + 915*C A 0 + 590*C A 1 + 316*C A 2 +
        120*C A 3 ≤ 1920*(A.length+U.length) := by
  have q := minus6 h
  have p := tri6 h
  rw [size6 A,size6 U]
  omega

theorem tight63 (h : Mixed A U) (n : A.length+U.length≤63) :
    C A 0+C A 1+C A 2+C A 3=0 ∧ C U 3+C U 4=0 ∧
    (18*C A 0+16*C A 1+8*C A 2 +
      (36*C U 0+12*C U 1) = 108) ∧
    375*C A 0+530*C A 1+680*C A 2+768*C A 3+720*C A 4+480*C A 5 +
      (750*C U 0+840*C U 1+840*C U 2+696*C U 3+384*C U 4) = 38070 := by
  have p := positive h
  have m : C U 6=0 := by have := negative h; omega
  have a : C A 0+C A 1+C A 2+C A 3=0 ∧ C U 3+C U 4=0 := by omega
  refine ⟨a.1,a.2,?_⟩
  have r := mass6 h
  have u := size6 A
  have v := size6 U
  have y := plus6 h
  have z := tri6 h
  omega

theorem tight64 (h : Mixed A U) (n : A.length+U.length≤64) (k : C U 6≠0) :
    C A 0+C A 1+C A 2+C A 3=0 ∧
    (18*C A 0+16*C A 1+8*C A 2 +
      (36*C U 0+12*C U 1) = 108) ∧
    825*C A 0+1170*C A 1+1524*C A 2+1800*C A 3+1920*C A 4+1920*C A 5+1920*C A 6 +
      (1560*C U 0+1800*C U 1+1920*C U 2+1920*C U 3+1920*C U 4+1920*C U 5) = 119880 := by
  have e := negative h
  have u := size6 A
  have v := size6 U
  have y := minus6 h
  have z := tri6 h
  omega

end Ternary.Aracari
