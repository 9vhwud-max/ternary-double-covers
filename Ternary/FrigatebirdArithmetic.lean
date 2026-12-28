import Ternary.FrigatebirdTwo

/-! Integer elimination for the four-axis price. -/
namespace Ternary.Frigatebird
open Lower Chart
set_option maxHeartbeats 310000
set_option maxRecDepth 4096

open Joint hiding row D
open DawnMix Hillstar Woodhen
variable {A U : List (Box 4)}

theorem arith (c t v w r : Nat)
    (l : 8≤c+2*v) (j : 144≤13*c+9*t+18*v+12*w)
    (mass : c+v+2*t+2*w+4*r=40)
    (m0 : c=0 → v=4 → 18≤2*t+3*w)
    (m1 : c≠1)
    (m2 : c=2 → t=4 → v=4 → w=1 → False)
    (m3 : c=3 → t=3 → v=3 → w=2 → False)
    (m4 : c=4 → t=7 → v=2 → w=0 → False)
    (m8 : c=8 → v=0 → 64≤4*c+6*t+3*v+8*w)
    (mv : v≤1 → 102≤8*c+6*t+10+11*v+8*w) :
    1002≤90*c+54*t+128*v+83*w := by
  apply Nat.le_of_not_gt
  intro q
  have x : 6*c+10*v≤68 ∧ 11*w+12*c+20*v≤137 := by
    clear m0 m1 m2 m3 m4 m8 mv
    omega
  have y : c=0 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 ∨
      c=7 ∨ c=8 ∨ c=9 ∨ c=10 ∨ c=11 := by
    clear m0 m2 m3 m4 m8 mv
    omega
  rcases y with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · clear m1 m2 m3 m4 m8 mv
    have hv : v=4 ∨ v=6 := by
      clear q j m0
      omega
    rcases hv with rfl|rfl
    · have := m0 rfl rfl; omega
    · omega
  · clear m0 m1 m3 m4 m8 mv
    have hv : v=4 := by
      clear q j m2
      omega
    rcases hv with rfl
    · by_cases a : w=1
      · exact m2 rfl (by clear m2; omega) rfl a
      · clear m2; omega
  · clear m0 m1 m2 m4 m8 mv
    have hv : v=3 ∨ v=5 := by
      clear q j m3
      omega
    rcases hv with rfl|rfl
    · by_cases a : w=2
      · exact m3 rfl (by clear m3; omega) rfl a
      · clear m3; omega
    · omega
  · clear m0 m1 m2 m3 m8 mv
    have hv : v=2 ∨ v=4 := by
      clear q j m4
      omega
    rcases hv with rfl|rfl
    · by_cases a : w=0
      · exact m4 rfl (by clear m4; omega) rfl a
      · clear m4; omega
    · omega
  · clear m0 m1 m2 m3 m4 m8 mv
    have hv : v=3 := by
      clear q j
      omega
    rcases hv with rfl
    · omega
  · clear m0 m1 m2 m3 m4 m8 mv
    have hv : v=2 := by
      clear q j
      omega
    rcases hv with rfl
    · omega
  · clear m0 m1 m2 m3 m4 m8
    have hv : v=1 := by
      clear q j mv
      omega
    rcases hv with rfl
    · have := mv (by decide); omega
  · clear m0 m1 m2 m3 m4 mv
    have hv : v=0 ∨ v=2 := by
      clear q j m8
      omega
    rcases hv with rfl|rfl
    · omega
    · omega
  · clear m0 m1 m2 m3 m4 m8
    have hv : v=1 := by
      clear q j mv
      omega
    rcases hv with rfl
    · have := mv (by decide); omega
  · clear m0 m1 m2 m3 m4 m8 mv
    have hv : v=0 := by
      clear q j
      omega
    rcases hv with rfl
    · omega
  · clear m0 m1 m2 m3 m4 m8 mv
    clear q j; omega

end Ternary.Frigatebird
