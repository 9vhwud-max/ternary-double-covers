import Ternary.RidgetailTests

/-! Integer cuts lead to incompatible bounds for rank four. -/
namespace Ternary.Ridgetail
open Lower Chart
set_option maxHeartbeats 5700000
set_option maxRecDepth 5706

open Meadowlark Copperbird
open Joint hiding row
open Shama Redcap

theorem impossible {x0 x1 x2 x3 x4 x5 x6 x7 x8 : Nat} (s : Tests x0 x1 x2 x3 x4 x5 x6 x7 x8) : False := by
  have r8 : x0≤0 := by
    have e := combine 2016000 s.r0 (combine 180 s.r1 (combine 1062 s.r2
      (combine 4571 s.r3 (combine 34825 s.r4 (combine 341775 s.r5 (combine 71246 s.r6 (combine 32256000 s.r7 (Nat.le_refl 0))))))))
    clear s
    omega
  have r9 : 21≤x8 := by
    have e := combine 9600 s.r0 (combine 6 s.r2 (combine 13 s.r3 (combine 175 s.r4
      (combine 1325 s.r5 (combine 398 s.r6 (combine 144000 s.r7 (Nat.le_refl 0)))))))
    clear s r8
    omega
  have r10 : x8≤21 := by
    have e := combine 31680 s.r0 (combine 18 s.r1 (combine 227 s.r3 (combine 385 s.r4
      (combine 10725 s.r5 (combine 80 s.r6 (combine 676800 s.r7 (Nat.le_refl 0)))))))
    clear s r8 r9
    omega
  have r11 := s.start (Nat.eq_zero_of_le_zero r8)
  have r12 : 23≤x7 := by
    have e := combine 30000 s.r0 (combine 3 s.r2 (combine 94 s.r3 (combine 5650 s.r5
      (combine 424800 s.r7 (combine 55200 r10 (combine 2745 r11 (Nat.le_refl 0)))))))
    clear s r8 r9 r10 r11
    omega
  have r13 : x7≤23 := by
    have e := combine 2928 s.r0 (combine 3 s.r2 (combine 94 s.r4 (combine 292 s.r5
      (combine 39 s.r6 (combine 45792 s.r7 (combine 1056 r10 (combine 670 r11 (Nat.le_refl 0))))))))
    clear s r8 r9 r10 r11 r12
    omega
  have r14 : 42≤x6 := by
    have e := combine 744 s.r0 (combine 1 s.r3 (combine 18 s.r4 (combine 44 s.r6
      (combine 9960 s.r7 (combine 1944 r10 (combine 180 r11 (combine 1200 r13 (Nat.le_refl 0))))))))
    clear s r8 r9 r10 r11 r12 r13
    omega
  have r15 : x6≤43 := by
    have e := combine 7560 s.r0 (combine 12 s.r2 (combine 203 s.r4 (combine 1687 s.r5
      (combine 129192 s.r7 (combine 8232 r9 (combine 15792 r12 (Nat.le_refl 0)))))))
    clear s r8 r9 r10 r11 r12 r13 r14
    omega
  have r16 : 60≤x5 := by
    have e := combine 2842 s.r0 (combine 1 s.r2 (combine 63 s.r4 (combine 371 s.r5
      (combine 38416 s.r7 (combine 7056 r10 (combine 4214 r13 (combine 2972 r15 (Nat.le_refl 0))))))))
    clear s r8 r9 r10 r11 r12 r13 r14 r15
    omega
  have r17 : x5≤62 := by
    have e := combine 300 s.r0 (combine 2 s.r3 (combine 25 s.r6 (combine 4800 s.r7
      (combine 225 r11 (combine 300 r12 (combine 600 r14 (Nat.le_refl 0)))))))
    clear s r8 r9 r10 r11 r12 r13 r14 r15 r16
    omega
  have r18 : 43≤x6 := by
    have e := combine 42 s.r0 (combine 1 s.r4 (combine 3 s.r5 (combine 1 s.r6
      (combine 528 s.r7 (combine 144 r10 (combine 102 r13 (combine 18 r17 (Nat.le_refl 0))))))))
    clear s r8 r9 r10 r11 r12 r13 r14 r15 r16 r17
    omega
  have r19 : x5≤60 := by
    have e := combine 27 s.r2 (combine 280 s.r4 (combine 70 s.r5 (combine 82320 s.r7
      (combine 82320 r9 (combine 7105 r11 (combine 82320 r12 (combine 39120 r18 (Nat.le_refl 0))))))))
    clear s r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18
    omega
  have r20 : x4≤45 := by
    have e := combine 59 s.r2 (combine 875 s.r4 (combine 1995 s.r5 (combine 200410 s.r7
      (combine 200410 r9 (combine 200410 r12 (combine 48426 r16 (combine 106010 r18 (Nat.le_refl 0))))))))
    clear s r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19
    omega
  have r21 : 46≤x4 := by
    have e := combine 1 s.r2 (combine 2450 s.r7 (combine 2450 r9 (combine 490 r11
      (combine 2450 r12 (combine 850 r18 (combine 126 r19 (Nat.le_refl 0)))))))
    clear s r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20
    omega
  omega

end Ternary.Ridgetail
